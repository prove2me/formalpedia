-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.retry_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:42.012076+00:00
-- url     : https://prove2.me/submissions/da7008bd-1555-49cd-b06c-dfbd1081684d

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RS3_F3R

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant

lemma expect_nonneg {α : Type} (s : Sampler α) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    0 ≤ s.expect g := by
  have := s.expect_mono (g := fun _ => (0 : ℝ)) hg
  rwa [Sampler.expect_const] at this

lemma expect_map {α β : Type} (f : α → β) (s : Sampler α) (g : β → ℝ) :
    (s.map f).expect g = s.expect (g ∘ f) := by
  unfold Sampler.map
  rw [Sampler.expect_bind]
  rfl

lemma sum_piFinset_succ {β : Type} (Q : Finset β) (J : ℕ) (g : (Fin (J + 1) → β) → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin (J + 1) => Q), g f =
      ∑ x ∈ Q, ∑ f ∈ Fintype.piFinset (fun _ : Fin J => Q), g (Fin.cons x f) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun f _ => (f 0, Fin.tail f)) (fun p _ => Fin.cons p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hf 0, fun i => hf _⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro f _; simp
  · intro p _; simp
  · intro f _; simp

open Classical in
lemma retry_bound {β : Type} (s : Sampler β) (S : Finset β)
    (hs : ∀ g : β → ℝ, s.expect g = unifAvg S g) (ok : β → Prop)
    (hpass : (S.card : ℝ) ≤ 2 * ((S.filter ok).card : ℝ)) (hS : 0 < S.card)
    (h : Option β → ℝ) (h0 : 0 ≤ h none) (h1 : ∀ x, 0 ≤ h (some x)) (m : ℕ) :
    (retry s ok m).expect h ≤
      (1 / 2 : ℝ) ^ m * h none + unifAvg (S.filter ok) (fun x => h (some x)) := by
  have havg : 0 ≤ unifAvg (S.filter ok) (fun x => h (some x)) := by
    unfold unifAvg
    exact div_nonneg (Finset.sum_nonneg fun x _ => h1 x) (Nat.cast_nonneg _)
  induction m with
  | zero =>
    show h none ≤ _
    simp; linarith
  | succ m ih =>
    show (s.bind fun x => if ok x then Sampler.ret (some x) else retry s ok m).expect h ≤ _
    rw [Sampler.expect_bind, hs]
    set E := (retry s ok m).expect h
    have hE0 : 0 ≤ E := expect_nonneg _ fun o => by cases o <;> simp [h0, h1]
    have hrw : (fun x => (if ok x then Sampler.ret (some x) else retry s ok m).expect h) =
        fun x => if ok x then h (some x) else E := by
      funext x; split_ifs <;> rfl
    rw [hrw]
    unfold unifAvg
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hc := Finset.card_filter_add_card_filter_not (s := S) (p := ok)
    set q := ((S.filter ok).card : ℝ)
    set r := ((S.filter fun x => ¬ ok x).card : ℝ)
    have hcR : q + r = S.card := by simp only [q, r]; norm_cast
    have hSR : (0 : ℝ) < S.card := by exact_mod_cast hS
    have hq : 0 < q := by linarith
    set A := ∑ x ∈ S.filter ok, h (some x)
    have hA : A = q * (A / q) := by field_simp
    rw [div_le_iff₀ hSR]
    have hr2 : r ≤ (S.card : ℝ) / 2 := by linarith
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have key : r * E ≤ r * ((1 / 2 : ℝ) ^ m * h none + A / q) :=
      mul_le_mul_of_nonneg_left ih hr0
    have hpow : r * (1 / 2 : ℝ) ^ m * h none ≤ (S.card : ℝ) * ((1 / 2 : ℝ) ^ (m + 1) * h none) := by
      rw [pow_succ]
      have : 0 ≤ (1 / 2 : ℝ) ^ m * h none := mul_nonneg (by positivity) h0
      nlinarith
    have hAq : 0 ≤ A / q := havg
    nlinarith

end RS3_F3R

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant

open Classical in
theorem solution {β : Type} (s : Sampler β) (S : Finset β)
    (hs : ∀ g : β → ℝ, s.expect g = unifAvg S g) (ok : β → Prop)
    (hpass : (S.card : ℝ) ≤ 2 * ((S.filter ok).card : ℝ)) (J NA : ℕ)
    (g : (Fin J → β) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (seqOpt J (retry s ok NA)).expect (fun o => o.elim 1 g) ≤
      J * (1 / 2 : ℝ) ^ NA + unifAvg (Fintype.piFinset fun _ : Fin J => S.filter ok) g := by
  have hS : 0 < S.card := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · exfalso
      have := hs (fun _ => 1)
      rw [Sampler.expect_const] at this
      unfold unifAvg at this
      rw [h] at this
      simp at this
    · exact h
  have hQ : (0 : ℝ) < ((S.filter ok).card : ℝ) := by
    have : (0 : ℝ) < S.card := by exact_mod_cast hS
    linarith
  set Q := S.filter ok
  induction J with
  | zero =>
    show g Fin.elim0 ≤ _
    unfold unifAvg
    have : Fintype.piFinset (fun _ : Fin 0 => Q) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_singleton, Fintype.mem_piFinset, IsEmpty.forall_iff, true_iff]; exact Subsingleton.elim _ _
    rw [this]; simp
  | succ J ih =>
    show (Sampler.bind (retry s ok NA) _).expect _ ≤ _
    rw [Sampler.expect_bind]
    set inner : β → ℝ := fun x =>
      (seqOpt J (retry s ok NA)).expect (fun o => o.elim 1 (fun f => g (Fin.cons x f)))
    refine le_trans (le_of_eq (congrArg (Sampler.expect (retry s ok NA))
      (a₂ := fun o => o.elim 1 inner) (funext fun o => ?_))) ?_
    · cases o with
      | none => rfl
      | some x =>
        show ((seqOpt J (retry s ok NA)).map _).expect _ = _
        rw [RS3_F3R.expect_map]
        congr 1
        funext o; cases o <;> rfl
    have hin0 : ∀ x, 0 ≤ inner x := fun x =>
      RS3_F3R.expect_nonneg _ fun o => by cases o <;> simp [hg]
    have hb := RS3_F3R.retry_bound s S hs ok hpass hS (fun o => o.elim 1 inner) (by simp)
      (fun x => hin0 x) NA
    refine hb.trans ?_
    try simp only [Option.elim]
    have hih : ∀ x, inner x ≤ J * (1 / 2 : ℝ) ^ NA +
        unifAvg (Fintype.piFinset fun _ : Fin J => Q) (fun f => g (Fin.cons x f)) :=
      fun x => ih (fun f => g (Fin.cons x f)) (fun f => hg _)
    have hstep : unifAvg Q inner ≤ J * (1 / 2 : ℝ) ^ NA +
        unifAvg Q (fun x => unifAvg (Fintype.piFinset fun _ : Fin J => Q)
          (fun f => g (Fin.cons x f))) := by
      unfold unifAvg
      rw [div_le_iff₀ hQ, add_mul, div_mul_cancel₀ _ hQ.ne']
      calc ∑ x ∈ Q, inner x ≤ ∑ x ∈ Q, (J * (1 / 2 : ℝ) ^ NA +
            (∑ f ∈ Fintype.piFinset (fun _ : Fin J => Q), g (Fin.cons x f)) /
              ((Fintype.piFinset fun _ : Fin J => Q).card : ℝ)) :=
            Finset.sum_le_sum fun x _ => hih x
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have heq : unifAvg Q (fun x => unifAvg (Fintype.piFinset fun _ : Fin J => Q)
          (fun f => g (Fin.cons x f))) = unifAvg (Fintype.piFinset fun _ : Fin (J + 1) => Q) g := by
      unfold unifAvg
      rw [RS3_F3R.sum_piFinset_succ, Fintype.card_piFinset, Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.sum_div]
      push_cast
      rw [div_div, pow_succ]
    rw [← heq]
    push_cast
    linarith

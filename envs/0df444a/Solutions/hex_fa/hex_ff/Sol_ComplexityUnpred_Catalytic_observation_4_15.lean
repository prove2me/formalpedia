-- Prove2me | solution 1 for ComplexityUnpred.Catalytic.observation_4_15
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:28:08.043175+00:00
-- url     : https://prove2.me/submissions/37ed0678-a6dc-448b-9691-41ede13cfcce

import Mathlib
import Definitions.hex_22.hex_ff.Def_ComplexityUnpred_Catalytic_LossyCoding

section
namespace ComplexityUnpred.Catalytic.Dev.O415

open InPlaceMachine

variable {n ℓ : ℕ}

lemma run_add (M : InPlaceMachine n ℓ) (a b : ℕ) (c : (Fin n → Bool) × (Fin ℓ → Bool)) :
    M.run (a + b) c = M.run a (M.run b c) := by
  simp [InPlaceMachine.run, Function.iterate_add_apply]

lemma run_succ (M : InPlaceMachine n ℓ) (t : ℕ) (c : (Fin n → Bool) × (Fin ℓ → Bool)) :
    M.run (t + 1) c = M.step (M.run t c) := by
  simp [InPlaceMachine.run, Function.iterate_succ_apply']

lemma halt_spec (M : InPlaceMachine n ℓ) (y : Fin n → Bool)
    (h : ∃ t, M.halted (M.run t (y, M.start)).2 = true) :
    M.halted (M.run (M.time y) (y, M.start)).2 = true ∧
      ∀ t < M.time y, M.halted (M.run t (y, M.start)).2 ≠ true := by
  constructor
  · exact Nat.sInf_mem (s := {t | M.halted (M.run t (y, M.start)).2 = true}) h
  · intro t ht hh
    exact Nat.notMem_of_lt_sInf (s := {t | M.halted (M.run t (y, M.start)).2 = true}) ht hh

lemma final_eq (M : InPlaceMachine n ℓ) (y y' : Fin n → Bool)
    (h : ∃ t, M.halted (M.run t (y, M.start)).2 = true)
    (h' : ∃ t, M.halted (M.run t (y', M.start)).2 = true)
    {t t' : ℕ} (ht : t < M.time y) (ht' : t' < M.time y')
    (e : M.run t (y, M.start) = M.run t' (y', M.start)) :
    M.run (M.time y) (y, M.start) = M.run (M.time y') (y', M.start) := by
  obtain ⟨H, N⟩ := halt_spec M y h
  obtain ⟨H', N'⟩ := halt_spec M y' h'
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt ht
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_lt ht'
  have e1 : M.run (M.time y) (y, M.start) = M.run (k + 1) (M.run t' (y', M.start)) := by
    rw [show M.time y = (k + 1) + t by omega, run_add, e]
  have e2 : M.run (M.time y') (y', M.start) = M.run (k' + 1) (M.run t' (y', M.start)) := by
    rw [show M.time y' = (k' + 1) + t' by omega, run_add]
  have kk : k = k' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · apply N' (k + 1 + t') (by omega)
      rw [run_add, ← e1]
      exact H
    · apply N (k' + 1 + t) (by omega)
      rw [run_add, e, ← e2]
      exact H'
  rw [e1, e2, kk]

lemma time_unique (M : InPlaceMachine n ℓ) (y : Fin n → Bool)
    (h : ∃ t, M.halted (M.run t (y, M.start)).2 = true)
    {t t' : ℕ} (ht : t < M.time y) (ht' : t' < M.time y)
    (e : M.run t (y, M.start) = M.run t' (y, M.start)) : t = t' := by
  obtain ⟨H, N⟩ := halt_spec M y h
  by_contra hne
  have key : ∀ {a b : ℕ}, a < b → b < M.time y → M.run a (y, M.start) = M.run b (y, M.start) → False := by
    intro a b hab hb eab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    -- run (a + m) = run (b + m)
    have per : ∀ m, M.run (m + a) (y, M.start) = M.run (m + b) (y, M.start) := by
      intro m
      rw [run_add, eab, run_add]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hb
    have := per (r + 1)
    rw [show r + 1 + b = M.time y by omega] at this
    apply N (r + 1 + a) (by omega)
    rw [this]
    exact H
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key hlt ht' e
  · exact key hlt ht e.symm


lemma prefix_snoc (s : Fin (n - 1) → Bool) (b : Bool) : prefixBits (snocBit s b) = s := by
  funext i
  simp [prefixBits, snocBit, i.isLt]

lemma initLabel_snocLabel (σ : Fin ℓ → Bool) (b : Bool) : initLabel (snocLabel σ b) = σ := by
  funext i; simp [initLabel, snocLabel]

lemma last_snocLabel (σ : Fin ℓ → Bool) (b : Bool) : snocLabel σ b (Fin.last ℓ) = b := by
  simp [snocLabel]

lemma final_tape (C : (Fin n → Bool) → Fin (n - 1) → Bool)
    (D : (Fin (n - 1) → Bool) → Fin n → Bool) (M : InPlaceMachine n ℓ) (hM : M.ComputesDext D)
    (x : Fin n → Bool) (hx : x ∈ NonSol C D) (b : Bool) :
    (M.run (M.time (snocBit (C x) b)) (snocBit (C x) b, M.start)).1 = x := by
  rw [(hM _).2]
  unfold Dext
  rw [prefix_snoc]
  simpa [NonSol] using hx

lemma uniq (C : (Fin n → Bool) → Fin (n - 1) → Bool)
    (D : (Fin (n - 1) → Bool) → Fin n → Bool) (M : InPlaceMachine n ℓ) (hM : M.ComputesDext D)
    (x x' : Fin n → Bool) (hx : x ∈ NonSol C D) (hx' : x' ∈ NonSol C D) (b b' : Bool) (t t' : ℕ)
    (ht : t < M.time (snocBit (C x) b)) (ht' : t' < M.time (snocBit (C x') b'))
    (h1 : (M.run t (snocBit (C x) b, M.start)).1 = (M.run t' (snocBit (C x') b', M.start)).1)
    (h2 : snocLabel (M.run t (snocBit (C x) b, M.start)).2 b
        = snocLabel (M.run t' (snocBit (C x') b', M.start)).2 b') :
    x = x' ∧ b = b' ∧ t = t' := by
  have hb : b = b' := by
    have := congrFun h2 (Fin.last ℓ)
    rwa [last_snocLabel, last_snocLabel] at this
  subst hb
  have hσ : (M.run t (snocBit (C x) b, M.start)).2 = (M.run t' (snocBit (C x') b, M.start)).2 := by
    have := congrArg initLabel h2
    rwa [initLabel_snocLabel, initLabel_snocLabel] at this
  have hc : M.run t (snocBit (C x) b, M.start) = M.run t' (snocBit (C x') b, M.start) :=
    Prod.ext h1 hσ
  have hf := final_eq M _ _ (hM _).1 (hM _).1 ht ht' hc
  have hxx : x = x' := by
    rw [← final_tape C D M hM x hx b, ← final_tape C D M hM x' hx' b, hf]
  subst hxx
  exact ⟨rfl, rfl, time_unique M _ (hM _).1 ht ht' hc⟩

lemma sum_le_one {ι : Type} (s : Finset ι) (c : ι → ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 < c i → 0 < c j → i = j) (h1 : ∀ i ∈ s, c i ≤ 1) :
    ∑ i ∈ s, c i ≤ 1 := by
  by_cases hex : ∃ i0 ∈ s, 0 < c i0
  · obtain ⟨i0, hi0, hc0⟩ := hex
    rw [Finset.sum_eq_single i0]
    · exact h1 i0 hi0
    · intro j hj hne
      by_contra hc
      exact hne (h j hj i0 hi0 (Nat.pos_of_ne_zero hc) hc0)
    · intro hn; exact absurd hi0 hn
  · push Not at hex
    simp only [nonpos_iff_eq_zero] at hex
    rw [Finset.sum_eq_zero hex]
    omega


lemma countP_bind' {α β : Type} (s : Multiset α) (f : α → Multiset β) (p : β → Prop) [DecidablePred p] :
    (s.bind f).countP p = (s.map (fun a => (f a).countP p)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.countP_add, ih]

end ComplexityUnpred.Catalytic.Dev.O415

namespace ComplexityUnpred.Catalytic
open Classical

theorem chk_observation_4_15 {n ℓ : ℕ} (C : (Fin n → Bool) → Fin (n - 1) → Bool)
    (D : (Fin (n - 1) → Bool) → Fin n → Bool) (M : InPlaceMachine n ℓ)
    (hM : M.ComputesDext D) :
    (lossyGraph C D M).IsDeterministic := by
  constructor
  · intro v l
    rw [← Multiset.countP_eq_card_filter]
    unfold lossyGraph
    simp only []
    rw [Dev.O415.countP_bind']
    simp only [Dev.O415.countP_bind', Multiset.countP_map]
    simp only [← Finset.sum_eq_multiset_sum]
    rw [← Finset.sum_product']
    apply Dev.O415.sum_le_one
    · rintro ⟨x, b⟩ hz ⟨x', b'⟩ hz' h1 h2
      obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp h1
      obtain ⟨t', ht'⟩ := Multiset.card_pos_iff_exists_mem.mp h2
      rw [Multiset.mem_filter] at ht ht'
      have hx := (Finset.mem_product.mp hz).1
      have hx' := (Finset.mem_product.mp hz').1
      obtain ⟨u1, u2, -⟩ := Dev.O415.uniq C D M hM x x' hx hx' b b' t t'
        (Multiset.mem_range.mp ht.1) (Multiset.mem_range.mp ht'.1)
        (by rw [ht.2.1, ht'.2.1]) (by rw [ht.2.2, ht'.2.2])
      rw [u1, u2]
    · rintro ⟨x, b⟩ hz
      have hx := (Finset.mem_product.mp hz).1
      have : ((Finset.range (M.time (snocBit (C x) b))).filter
        (fun t => (M.run t (snocBit (C x) b, M.start)).1 = v ∧
          snocLabel (M.run t (snocBit (C x) b, M.start)).2 b = l)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro t ht t' ht'
        rw [Finset.mem_filter] at ht ht'
        obtain ⟨-, -, u3⟩ := Dev.O415.uniq C D M hM x x hx hx b b t t'
          (Finset.mem_range.mp ht.1) (Finset.mem_range.mp ht'.1)
          (by rw [ht.2.1, ht'.2.1]) (by rw [ht.2.2, ht'.2.2])
        exact u3
      exact this
  · intro e he i hi
    unfold lossyGraph at he ⊢
    simp only [Multiset.mem_bind, Multiset.mem_map, Multiset.mem_range, Finset.mem_val,
      Finset.mem_univ, true_and] at he
    obtain ⟨x, hx, b, t, ht, rfl⟩ := he
    simp only [] at hi ⊢
    rw [Dev.O415.initLabel_snocLabel]
    apply M.step_local (M.run t (snocBit (C x) b, M.start)).1 (M.run t (snocBit (C x) b, M.start)).2 i
    rw [Dev.O415.run_succ] at hi
    exact fun h => hi h.symm

end ComplexityUnpred.Catalytic
end

theorem solution : type_of% @ComplexityUnpred.Catalytic.chk_observation_4_15 := @ComplexityUnpred.Catalytic.chk_observation_4_15

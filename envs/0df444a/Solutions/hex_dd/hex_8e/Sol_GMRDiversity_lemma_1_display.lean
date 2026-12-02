-- Prove2me | solution 1 for GMRDiversity.lemma_1_display
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:18:34.087439+00:00
-- url     : https://prove2.me/submissions/2043bbe5-5c0e-4fac-8a81-d324438d5034

import Mathlib
import Definitions.hex_b7.hex_6b.Def_GMRDiversity_value
import Definitions.hex_a0.hex_d3.Def_GMRDiversity_expectedHit
import Definitions.hex_03.hex_72.Def_GMRDiversity_poolSpan
import Theorems.hex_82.hex_5a.Thm_GMRDiversity_lemma_1_coset
import Theorems.hex_68.hex_ca.Thm_GMRDiversity_lemma_1_span

section
namespace GMRDiversity.Dev.Ex

noncomputable def E {α : Type*} (p : PMF α) (g : α → ENNReal) : ENNReal := ∑' a, p a * g a

theorem E_pure {α : Type*} (a : α) (g : α → ENNReal) : E (PMF.pure a) g = g a := by
  unfold E
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem E_bind {α β : Type*} (p : PMF α) (f : α → PMF β) (g : β → ENNReal) :
    E (p.bind f) g = E p (fun a => E (f a) g) := by
  unfold E
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  ring

theorem E_map {α β : Type*} (h : α → β) (p : PMF α) (g : β → ENNReal) :
    E (p.map h) g = E p (fun a => g (h a)) := by
  rw [← PMF.bind_pure_comp, E_bind]
  simp [E_pure]

theorem E_le {α : Type*} (p : PMF α) (g : α → ENNReal) (B : ENNReal)
    (h : ∀ a ∈ p.support, g a ≤ B) : E p g ≤ B := by
  unfold E
  calc ∑' a, p a * g a ≤ ∑' a, p a * B := by
        apply ENNReal.tsum_le_tsum
        intro a
        by_cases ha : a ∈ p.support
        · exact mul_le_mul_right (h a ha) _
        · rw [(PMF.mem_support_iff _ _).not, not_not] at ha
          simp [ha]
    _ = B := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem E_add_const {α : Type*} (p : PMF α) (c : ENNReal) (h : α → ENNReal) :
    E p (fun a => c + h a) = c + E p h := by
  unfold E
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem E_ind {α : Type*} (p : PMF α) (S : Set α) :
    E p (S.indicator (fun _ => (1 : ENNReal))) = p.toOuterMeasure S := by
  unfold E
  rw [PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ S <;> simp [Set.indicator, ha]

theorem E_mono {α : Type*} (p : PMF α) (g g' : α → ENNReal) (h : ∀ a, g a ≤ g' a) :
    E p g ≤ E p g' := by
  unfold E
  exact ENNReal.tsum_le_tsum (fun a => mul_le_mul_right (h a) _)

end GMRDiversity.Dev.Ex
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive

namespace Dev.Val

/-- the event "target already queried" -/
def Ev {n : ℕ} : Set (List (Cand n) × Bool) := {s | s.2 = true}

theorem runLaw_succ {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (T : ℕ) :
    runLaw π x (T + 1) = (runLaw π x T).bind (roundStep π x (T + 1)) := rfl

theorem outer_le_one {α : Type*} (p : PMF α) (S : Set α) : p.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' a, S.indicator p a ≤ ∑' a, p a := ENNReal.tsum_le_tsum (fun a => Set.indicator_le_self _ _ a)
    _ = 1 := p.tsum_coe

end Dev.Val
end GMRDiversity
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Ex GMRDiversity.Dev.Val

namespace Dev.Dp

noncomputable def cT (n w T t : ℕ) : ENNReal :=
  ∑ j ∈ Finset.Ico (t + 1) (T + 1), (2 : ENNReal) ^ (min w (j - 1)) / 2 ^ n

noncomputable def dT (n w t : ℕ) : ENNReal := (2 : ENNReal) ^ (min w t) / 2 ^ n

def Good {n : ℕ} (w : ℕ) (x : V n) (t : ℕ) (s : List (Cand n) × Bool) : Prop :=
  s.2 = false ∧ x ∉ poolSpan s.1 ∧ Module.finrank (ZMod 2) (poolSpan s.1) ≤ min w t

open Classical in
noncomputable def Phi (n w T : ℕ) (x : V n) (t : ℕ) (s : List (Cand n) × Bool) : ENNReal :=
  if Good w x t s then min 1 (cT n w T t) else 1

theorem Phi_le_one (n w T : ℕ) (x : V n) (t : ℕ) (s : List (Cand n) × Bool) :
    Phi n w T x t s ≤ 1 := by
  unfold Phi
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem cT_succ (n w T t : ℕ) (ht : t < T) : cT n w T t = dT n w t + cT n w T (t + 1) := by
  unfold cT dT
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp

theorem finrank_poolSpan_le {n w : ℕ} (π : LivePoolPolicy n w) (t : ℕ) (P : List (Cand n))
    (a : Option (Fin P.length × Fin P.length)) (z : Cand n) (r : Bool) (P' : List (Cand n))
    (hP' : P' ∈ (π.keep t P a z r).support) :
    Module.finrank (ZMod 2) (poolSpan P') ≤ w := by
  classical
  have hlen := (π.keep_valid t P a z r P' hP').1
  have hset : {a | ∃ y ∈ P', y.1 = a} = ↑((P'.map Prod.fst).toFinset) := by
    ext x; simp
  unfold poolSpan
  rw [hset]
  refine (finrank_span_finset_le_card _).trans ?_
  refine (List.toFinset_card_le _).trans ?_
  simpa using hlen

theorem finrank_sup_single_le {n : ℕ} (S : Submodule (ZMod 2) (V n)) (v : V n) :
    Module.finrank (ZMod 2) ↥(S ⊔ Submodule.span (ZMod 2) {v}) ≤ Module.finrank (ZMod 2) S + 1 := by
  have h := Submodule.finrank_add_le_finrank_add_finrank S (Submodule.span (ZMod 2) {v})
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) ≤ 1 := by
    by_cases hv : v = 0
    · rw [Submodule.span_singleton_eq_bot.mpr hv, finrank_bot]; omega
    · rw [finrank_span_singleton hv]
  omega

theorem step_notgood {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (T t : ℕ)
    (s : List (Cand n) × Bool) :
    E (roundStep π x (t + 1) s) (Phi n w T x (t + 1)) ≤ 1 := by
  apply E_le
  intro s' _
  exact Phi_le_one _ _ _ _ _ _

theorem step_good_some {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (T t : ℕ)
    (P : List (Cand n)) (hx : x ∉ poolSpan P) (hdim : Module.finrank (ZMod 2) (poolSpan P) ≤ min w t)
    (i j : Fin P.length) :
    E (π.keep (t + 1) P (some (i, j)) (P.get i + P.get j)
        (hit x (P.get i + P.get j))) (fun P' => Phi n w T x (t + 1) (P', false || hit x (P.get i + P.get j)))
      ≤ min 1 (cT n w T (t + 1)) := by
  apply E_le
  intro P' hP'
  have hsp := (lemma_1_span π (t + 1) P (some (i, j)) (P.get i + P.get j) _ P' hP').1 i j rfl
  have hz1 : (P.get i + P.get j).1 ∈ poolSpan P := by
    have h := hsp.1
    refine (Submodule.span_le.mpr ?_) h
    intro y hy
    rcases hy with rfl | hy
    · exact Submodule.subset_span ⟨P.get i, List.get_mem _ _, rfl⟩
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact Submodule.subset_span ⟨P.get j, List.get_mem _ _, rfl⟩
  have hhit : hit x (P.get i + P.get j) = false := by
    unfold hit
    simp only [decide_eq_false_iff_not]
    intro h
    exact hx (h ▸ hz1)
  have : Good w x (t + 1) (P', false || hit x (P.get i + P.get j)) := by
    refine ⟨by rw [hhit]; rfl, fun h => hx (hsp.2 h), ?_⟩
    show Module.finrank (ZMod 2) (poolSpan P') ≤ min w (t + 1)
    refine le_min (finrank_poolSpan_le π _ _ _ _ _ _ hP') ?_
    have := Submodule.finrank_mono hsp.2
    have := le_trans this hdim
    have := (min_le_right w t)
    omega
  unfold Phi
  rw [if_pos this]

theorem step_good_none {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (T t : ℕ)
    (P : List (Cand n)) (hx : x ∉ poolSpan P) (hdim : Module.finrank (ZMod 2) (poolSpan P) ≤ min w t) :
    E (genLaw x) (fun z => E (π.keep (t + 1) P none z (hit x z))
        (fun P' => Phi n w T x (t + 1) (P', false || hit x z)))
      ≤ min 1 (cT n w T (t + 1)) + dT n w t := by
  classical
  set Zs : Set (Cand n) := {z | x ∈ poolSpan P ⊔ Submodule.span (ZMod 2) {z.1}} with hZs
  have h1 : ∀ z : Cand n, E (π.keep (t + 1) P none z (hit x z))
        (fun P' => Phi n w T x (t + 1) (P', false || hit x z)) ≤
      min 1 (cT n w T (t + 1)) + Zs.indicator (fun _ => (1 : ENNReal)) z := by
    intro z
    by_cases hz : z ∈ Zs
    · rw [Set.indicator_of_mem hz]
      apply E_le
      intro P' _
      exact (Phi_le_one _ _ _ _ _ _).trans le_add_self
    · rw [Set.indicator_of_notMem hz, add_zero]
      apply E_le
      intro P' hP'
      have hz' : x ∉ poolSpan P ⊔ Submodule.span (ZMod 2) {z.1} := hz
      have hsp := (lemma_1_span π (t + 1) P none z _ P' hP').2.1
      have hhit : hit x z = false := by
        unfold hit
        simp only [decide_eq_false_iff_not]
        intro h
        apply hz'
        rw [← h]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have : Good w x (t + 1) (P', false || hit x z) := by
        refine ⟨by rw [hhit]; rfl, fun h => hz' (hsp h), ?_⟩
        show Module.finrank (ZMod 2) (poolSpan P') ≤ min w (t + 1)
        refine le_min (finrank_poolSpan_le π _ _ _ _ _ _ hP') ?_
        have h2 := Submodule.finrank_mono hsp
        have h3 := finrank_sup_single_le (poolSpan P) z.1
        have h4 := min_le_right w t
        omega
      unfold Phi
      rw [if_pos this]
  calc E (genLaw x) (fun z => E (π.keep (t + 1) P none z (hit x z))
        (fun P' => Phi n w T x (t + 1) (P', false || hit x z)))
      ≤ E (genLaw x) (fun z => min 1 (cT n w T (t + 1)) + Zs.indicator (fun _ => (1 : ENNReal)) z) :=
        E_mono _ _ _ h1
    _ = min 1 (cT n w T (t + 1)) + (genLaw x).toOuterMeasure Zs := by
        rw [E_add_const, E_ind]
    _ ≤ min 1 (cT n w T (t + 1)) + dT n w t := by
        refine add_le_add_right ?_ _
        unfold genLaw
        rw [PMF.toOuterMeasure_map_apply]
        have hc := (lemma_1_coset (poolSpan P) x hx).2.2.2 w (t + 1) (by simpa using hdim)
        have : (fun a : V n => (a, dot a x)) ⁻¹' Zs =
            {a | x ∈ poolSpan P ⊔ Submodule.span (ZMod 2) {a}} := rfl
        rw [this]
        simpa [dT] using hc

theorem step {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (T t : ℕ) (ht : t < T)
    (s : List (Cand n) × Bool) :
    E (roundStep π x (t + 1) s) (Phi n w T x (t + 1)) ≤ Phi n w T x t s := by
  by_cases hg : Good w x t s
  · have hP : Phi n w T x t s = min 1 (cT n w T t) := by unfold Phi; rw [if_pos hg]
    rw [hP]
    refine le_min (step_notgood π x T t s) ?_
    obtain ⟨P, b⟩ := s
    obtain ⟨hb, hx, hdim⟩ := hg
    simp only at hb hx hdim
    subst hb
    rw [cT_succ n w T t ht]
    unfold roundStep
    rw [E_bind]
    apply E_le
    intro a _
    rw [E_bind]
    rcases a with _ | ⟨i, j⟩
    · have : (queryLaw x P none) = genLaw x := rfl
      simp only [this, E_map]
      refine (step_good_none π x T t P hx hdim).trans ?_
      rw [add_comm]
      exact add_le_add_right (min_le_right (1 : ENNReal) _) _
    · have : (queryLaw x P (some (i, j))) = PMF.pure (P.get i + P.get j) := rfl
      simp only [this, E_pure, E_map]
      refine (step_good_some π x T t P hx hdim i j).trans ?_
      exact (min_le_right _ _).trans le_add_self
  · have : Phi n w T x t s = 1 := by unfold Phi; rw [if_neg hg]
    rw [this]
    exact step_notgood π x T t s

end Dev.Dp

end GMRDiversity
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Ex GMRDiversity.Dev.Val GMRDiversity.Dev.Dp

namespace Dev.Di

theorem mass_le {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (hx : x ≠ 0) (T : ℕ) :
    (runLaw π x T).toOuterMeasure Ev ≤ cT n w T 0 := by
  have key : ∀ t ≤ T, E (runLaw π x t) (Phi n w T x t) ≤ min 1 (cT n w T 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : runLaw π x 0 = PMF.pure ([], false) := rfl
      rw [h0, E_pure]
      have hg : Good w x 0 (([] : List (Cand n)), false) := by
        refine ⟨rfl, ?_, ?_⟩
        · have : poolSpan (([] : List (Cand n))) = ⊥ := by simp [poolSpan]
          rw [this, Submodule.mem_bot]; exact hx
        · have : poolSpan (([] : List (Cand n))) = ⊥ := by simp [poolSpan]
          show Module.finrank (ZMod 2) (poolSpan ([] : List (Cand n))) ≤ min w 0
          rw [this, finrank_bot]; exact Nat.zero_le _
      unfold Phi
      rw [if_pos hg]
    | succ t ih =>
      intro ht
      rw [runLaw_succ, E_bind]
      refine le_trans (E_mono _ _ _ (fun s => step π x T t (by omega) s)) (ih (by omega))
  have h1 := key T le_rfl
  rw [← E_ind (runLaw π x T) Ev]
  calc E (runLaw π x T) (Ev.indicator fun _ => (1 : ENNReal))
      ≤ E (runLaw π x T) (Phi n w T x T) := by
        apply E_mono
        intro s
        by_cases hs : s ∈ (Ev (n := n))
        · have hng : ¬ Good w x T s := fun h => by
            have h2 : s.2 = true := hs
            rw [h.1] at h2; exact Bool.false_ne_true h2
          rw [Set.indicator_of_mem hs]
          unfold Phi; rw [if_neg hng]
        · rw [Set.indicator_of_notMem hs]; exact bot_le
    _ ≤ min 1 (cT n w T 0) := h1
    _ ≤ cT n w T 0 := min_le_right _ _

end Dev.Di

open Dev.Di in
theorem chk_lemma_1_display {n w : ℕ} (π : LivePoolPolicy n w) (T : ℕ) :
    value π T ≤ (1 + ∑ j ∈ Finset.Icc 1 T, (2 : ℝ) ^ min w (j - 1)) / 2 ^ n := by
  classical
  set C : ℝ := ∑ j ∈ Finset.Icc 1 T, (2 : ℝ) ^ min w (j - 1) / 2 ^ n with hC
  have hC0 : 0 ≤ C := by positivity
  have hCeq : (1 + ∑ j ∈ Finset.Icc 1 T, (2 : ℝ) ^ min w (j - 1)) / 2 ^ n = ((2 : ℝ) ^ n)⁻¹ + C := by
    rw [hC, ← Finset.sum_div, add_div, one_div]
  have hcT : (cT n w T 0).toReal = C := by
    unfold cT
    have : Finset.Ico (0 + 1) (T + 1) = Finset.Icc 1 T := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [this, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_pow]
      simp
    · intro j _
      exact ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
        (pow_ne_zero _ (by norm_num))
  have hcTtop : cT n w T 0 ≠ ⊤ := by
    unfold cT
    rw [ENNReal.sum_ne_top]
    intro j _
    exact ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (pow_ne_zero _ (by norm_num))
  have hx : ∀ x : V n, ((runLaw π x T).toOuterMeasure {s | s.2 = true}).toReal ≤
      (if x = 0 then 1 else 0) + C := by
    intro x
    by_cases h0 : x = 0
    · rw [if_pos h0]
      have : ((runLaw π x T).toOuterMeasure {s | s.2 = true}).toReal ≤ 1 := by
        have := outer_le_one (runLaw π x T) {s | s.2 = true}
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
      linarith
    · rw [if_neg h0, zero_add, ← hcT]
      exact ENNReal.toReal_mono hcTtop (mass_le π x h0 T)
  unfold value
  rw [hCeq]
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, ((runLaw π x T).toOuterMeasure {s | s.2 = true}).toReal
      ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, ((if x = 0 then (1 : ℝ) else 0) + C) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hx x)) (by positivity)
    _ = ((2 : ℝ) ^ n)⁻¹ + C := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : V n), if_pos (Finset.mem_univ _)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_1_display := @GMRDiversity.chk_lemma_1_display

-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_lt_of_ne_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:12:38.868242+00:00
-- url     : https://prove2.me/submissions/17b3f666-d951-4fe1-aca5-3bc2fc0cd2f3

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_4a.hex_f8.Thm_BOLDSelect_Balance_gammaRate_eq_of_solution
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

/-- Strict tangent inequality for a function with strictly increasing derivative on a segment. -/
lemma uq2_strict_tangent {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (q c d : ℝ)
    (hdom : ∀ v ∈ uIcc c d, (v, q) ∈ effDom Fam x)
    (hS : ∀ u v, (u, q) ∈ effDom Fam x → (v, q) ∈ effDom Fam x → u < v →
      rateD Fam x u q < rateD Fam x v q)
    {w v : ℝ} (hw : w ∈ uIcc c d) (hv : v ∈ uIcc c d) (hne : v ≠ w) :
    (rateI Fam x w q).toReal + rateD Fam x w q * (v - w) < (rateI Fam x v q).toReal := by
  have hseg : ∀ t ∈ uIcc w v, (t, q) ∈ effDom Fam x := fun t ht =>
    hdom t (uIcc_subset_uIcc hw hv ht)
  have hder : ∀ t ∈ uIcc w v, HasDerivAt (fun s => (rateI Fam x s q).toReal) (rateD Fam x t q) t :=
    fun t ht => (rateI_differentiableAt_of_mem_effDom Fam x t q (hFam x q) (hseg t ht)).hasDerivAt
  have hcont : ∀ a b, uIcc a b ⊆ uIcc w v →
      ContinuousOn (fun s => (rateI Fam x s q).toReal) (Icc a b) := fun a b hab t ht =>
    (hder t (hab (Icc_subset_uIcc ht))).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with h | h
  · -- v < w
    have hsub : uIcc v w ⊆ uIcc w v := by rw [uIcc_comm]
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => (rateI Fam x s q).toReal)
      (fun t => rateD Fam x t q) h (hcont v w hsub)
      (fun t ht => hder t (hsub (Icc_subset_uIcc (Ioo_subset_Icc_self ht))))
    have hξd : rateD Fam x ξ q < rateD Fam x w q :=
      hS ξ w (hseg ξ (hsub (Icc_subset_uIcc (Ioo_subset_Icc_self hξ))))
        (hseg w left_mem_uIcc) hξ.2
    rw [eq_div_iff (sub_pos.2 h).ne'] at hξeq
    nlinarith [sub_pos.2 h]
  · -- w < v
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => (rateI Fam x s q).toReal)
      (fun t => rateD Fam x t q) h (hcont w v subset_rfl)
      (fun t ht => hder t (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
    have hξd : rateD Fam x w q < rateD Fam x ξ q :=
      hS w ξ (hseg w left_mem_uIcc) (hseg ξ (Icc_subset_uIcc (Ioo_subset_Icc_self hξ))) hξ.1
    rw [eq_div_iff (sub_pos.2 h).ne'] at hξeq
    nlinarith [sub_pos.2 h]

lemma uq2_rateE {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u q : ℝ)
    (h : (u, q) ∈ effDom Fam x) :
    rateE Fam x u q = ENNReal.ofReal (rateI Fam x u q).toReal := by
  unfold rateE
  exact EReal.toENNReal_of_ne_top (interior_subset h)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M) (hx : θ x ∈ Θ x) (hy : θ y ∈ Θ y)
    (hSx : ∀ q u v, (u, q) ∈ effDom Fam x → (v, q) ∈ effDom Fam x → u < v →
      rateD Fam x u q < rateD Fam x v q)
    (hSy : ∀ q u v, (u, q) ∈ effDom Fam y → (v, q) ∈ effDom Fam y → u < v →
      rateD Fam y u q < rateD Fam y v q)
    (hN : 0 < N x ∨ 0 < N y)
    (u : ℝ) (hu : u ∈ uIcc (θ x) (θ y))
    (heq : (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0)
    (v : ℝ) (hv : v ∈ uIcc (θ x) (θ y)) (hvu : v ≠ u) :
    gammaRate Fam N θ x y <
      (N x : ℝ≥0∞) * rateE Fam x v (θ x) + (N y : ℝ≥0∞) * rateE Fam y v (θ y) := by
  have hdx : ∀ w ∈ uIcc (θ x) (θ y), (w, θ x) ∈ effDom Fam x := fun w hw =>
    hΘ.2.2 x y (θ x) hx (θ y) hy w hw
  have hdy : ∀ w ∈ uIcc (θ x) (θ y), (w, θ y) ∈ effDom Fam y := fun w hw =>
    hΘ.2.2 y x (θ y) hy (θ x) hx w (by rwa [uIcc_comm])
  rw [gammaRate_eq_of_solution Fam hFam μ Θ a b hΘ N θ x y hx hy u hu heq]
  have t1 := uq2_strict_tangent Fam hFam x (θ x) (θ x) (θ y) hdx (hSx (θ x)) hu hv hvu
  have t2 := uq2_strict_tangent Fam hFam y (θ y) (θ x) (θ y) hdy (hSy (θ y)) hu hv hvu
  have n1 : 0 ≤ (rateI Fam x u (θ x)).toReal :=
    EReal.toReal_nonneg (rateI_nonneg Fam x _ _ (hFam _ _))
  have n2 : 0 ≤ (rateI Fam y u (θ y)).toReal :=
    EReal.toReal_nonneg (rateI_nonneg Fam y _ _ (hFam _ _))
  have hNx : (0 : ℝ) ≤ N x := Nat.cast_nonneg _
  have hNy : (0 : ℝ) ≤ N y := Nat.cast_nonneg _
  set A := (rateI Fam x u (θ x)).toReal
  set B := (rateI Fam y u (θ y)).toReal
  set A' := (rateI Fam x v (θ x)).toReal
  set B' := (rateI Fam y v (θ y)).toReal
  have key : (N x : ℝ) * A + (N y : ℝ) * B < (N x : ℝ) * A' + (N y : ℝ) * B' := by
    have h3 : (N x : ℝ) * (rateD Fam x u (θ x) * (v - u)) + (N y : ℝ) * (rateD Fam y u (θ y) * (v - u))
        = ((N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y)) * (v - u) := by ring
    rw [heq, zero_mul] at h3
    rcases hN with h | h
    · have h' : (0 : ℝ) < N x := by exact_mod_cast h
      have e1 := mul_lt_mul_of_pos_left t1 h'
      have e2 := mul_le_mul_of_nonneg_left t2.le hNy
      nlinarith
    · have h' : (0 : ℝ) < N y := by exact_mod_cast h
      have e1 := mul_le_mul_of_nonneg_left t1.le hNx
      have e2 := mul_lt_mul_of_pos_left t2 h'
      nlinarith
  have n3 : 0 ≤ A' := EReal.toReal_nonneg (rateI_nonneg Fam x _ _ (hFam _ _))
  have n4 : 0 ≤ B' := EReal.toReal_nonneg (rateI_nonneg Fam y _ _ (hFam _ _))
  rw [uq2_rateE Fam x u _ (hdx u hu), uq2_rateE Fam y u _ (hdy u hu),
    uq2_rateE Fam x v _ (hdx v hv), uq2_rateE Fam y v _ (hdy v hv)]
  rw [← ENNReal.ofReal_natCast (N x), ← ENNReal.ofReal_natCast (N y),
    ← ENNReal.ofReal_mul hNx, ← ENNReal.ofReal_mul hNx, ← ENNReal.ofReal_mul hNy,
    ← ENNReal.ofReal_mul hNy, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hl : 0 ≤ (N x : ℝ) * A + (N y : ℝ) * B := by positivity
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl).2 key

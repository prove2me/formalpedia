-- Prove2me | solution 1 for Kyprianou.Ch09.boundedMartingaleOptionalWithLocalEnvelopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:36:02.599015+00:00
-- url     : https://prove2.me/submissions/7414f7df-ea48-4ab5-baa8-973ba6cea66c

import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_bc.hex_67.Thm_Kyprianou_Ch09_gridOptionalBoundV1
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_3b.hex_a4.Thm_AvramDividend_Classical_dyadic_ceiling_index_sublevel_measurable

open MeasureTheory Set Filter Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hZ : Martingale Z F P)
    (hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ w, τ w ≤ T)
    (M : Ω → ℝ) (hM : Integrable M P)
    (hDom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τ w ≤ t → t ≤ τ w + 1 → ‖Z t w‖ ≤ M w) :
    Integrable (fun w => Z (τ w) w) P ∧
      (∫ w, Z (τ w) w ∂P) = ∫ w, Z 0 w ∂P := by
  let t (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0)^n
  let ρ (n : ℕ) (w : Ω) : ℕ := Nat.ceil ((τ w : ℝ) * (2 : ℝ)^n)
  let R (n : ℕ) (w : Ω) : ℝ≥0 := t n (ρ n w)
  let f (n : ℕ) (w : Ω) : ℝ := Z (R n w) w
  have hDisc (n : ℕ) : Integrable (f n) P ∧
      (∫ w, f n w ∂P) = ∫ w, Z 0 w ∂P := by
    have ht : Monotone (t n) := by
      intro i j hij
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (show 0 ≤ (2 : ℝ≥0)^n from zero_le)
    have h0 : t n 0 = 0 := by simp [t]
    have hρ (w : Ω) : ρ n w ≤ Nat.ceil ((T : ℝ) * (2 : ℝ)^n) :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hT w)
        (pow_nonneg (by norm_num) _))
    have hMeas := AvramDividend.Classical.dyadic_ceiling_index_sublevel_measurable F τ hτ n
    have h1 := Kyprianou.Ch09.gridOptionalBoundV1 P F Z hZ.supermartingale (t n) ht h0
      (ρ n) _ hρ hMeas
    have h2 := Kyprianou.Ch09.gridOptionalBoundV1 P F (-Z) hZ.neg.supermartingale (t n) ht h0
      (ρ n) _ hρ hMeas
    have hrev : (∫ w, Z 0 w ∂P) ≤ ∫ w, f n w ∂P := by
      have h := h2.2
      change (∫ w, -(f n w) ∂P) ≤ ∫ w, -(Z 0 w) ∂P at h
      simpa only [integral_neg, neg_le_neg_iff] using h
    exact ⟨h1.1,le_antisymm h1.2 hrev⟩
  have hLower (n : ℕ) (w : Ω) : τ w ≤ R n w := by
    have hp : (0 : ℝ) < (2 : ℝ)^n := pow_pos (by norm_num) _
    have hh := (le_div_iff₀ hp).mpr (Nat.le_ceil ((τ w : ℝ) * (2 : ℝ)^n))
    apply NNReal.coe_le_coe.mp
    simpa [R,t,ρ] using hh
  have hUpper (n : ℕ) (w : Ω) : R n w ≤ τ w + 1 := by
    have hp : (0 : ℝ) < (2 : ℝ)^n := pow_pos (by norm_num) _
    have hp1 : (1 : ℝ) ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (τ w : ℝ) * (2 : ℝ)^n by positivity)
    apply NNReal.coe_le_coe.mp
    change ((R n w : ℝ≥0) : ℝ) ≤ ((τ w + 1 : ℝ≥0) : ℝ)
    push_cast
    change (Nat.ceil ((τ w : ℝ) * (2 : ℝ)^n) : ℝ) / (2 : ℝ)^n ≤ (τ w : ℝ) + 1
    apply (div_le_iff₀ hp).mpr
    nlinarith only [hc,hp1]
  have hLim : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (Z (τ w) w)) := by
    filter_upwards [hr] with w hw
    have hR : Tendsto (fun n => R n w) atTop (𝓝 (τ w)) :=
      AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto (τ w)
    have hc : Tendsto (fun n => R n w) atTop (𝓝[Ici (τ w)] (τ w)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hR,Eventually.of_forall (fun n => hLower n w)⟩
    exact (hw (τ w)).tendsto.comp hc
  have hl := tendsto_integral_of_dominated_convergence M
    (fun n => (hDisc n).1.aestronglyMeasurable) hM
    (fun n => hDom.mono fun w hw => hw _ (hLower n w) (hUpper n w)) hLim
  have hz : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (∫ w, Z 0 w ∂P)) := by
    have he : (fun n => ∫ w, f n w ∂P) = fun _ => ∫ w, Z 0 w ∂P :=
      funext fun n => (hDisc n).2
    rw [he]
    exact tendsto_const_nhds
  have hm : AEMeasurable (fun w => Z (τ w) w) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hDisc n).1.aemeasurable) hLim
  have hi := hM.mono' hm.aestronglyMeasurable
    (hDom.mono fun w hw => hw (τ w) le_rfl (le_add_of_nonneg_right zero_le))
  exact ⟨hi,tendsto_nhds_unique hl hz⟩

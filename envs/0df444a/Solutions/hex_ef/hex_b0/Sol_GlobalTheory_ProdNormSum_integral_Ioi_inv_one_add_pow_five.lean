-- Prove2me | solution 1 for GlobalTheory.ProdNormSum.integral_Ioi_inv_one_add_pow_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:24.21626+00:00
-- url     : https://prove2.me/submissions/25c35b07-d71d-433d-9ecb-bc4d250f4c63

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum
namespace GlobalTheory.ProdNormSum
theorem _root_.solution :
    IntegrableOn (fun y : ℝ => ((1 + y) ^ 5)⁻¹) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), ((1 + y) ^ 5)⁻¹ = 1 / 4 := by
  set g : ℝ → ℝ := fun y => -(((1 + y) ^ 4)⁻¹ / 4) with hg
  have hder' : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (((1 + x) ^ 5)⁻¹) x := by
    intro x hx
    have hx0 : (0 : ℝ) < 1 + x := by linarith
    have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ 4) (4 * (1 + x) ^ 3) x := by
      have := (hasDerivAt_pow 4 (1 + x)).comp x ((hasDerivAt_id x).const_add 1)
      simp only [Nat.cast_ofNat, mul_one] at this
      exact this
    have h2 := (h1.inv (by positivity)).div_const 4 |>.neg
    have h3 : HasDerivAt g (-(-(4 * (1 + x) ^ 3) / ((1 + x) ^ 4) ^ 2 / 4)) x := h2
    refine h3.congr_deriv ?_
    have : (1 + x) ^ 4 ≠ 0 := by positivity
    have : (1 + x) ^ 5 ≠ 0 := by positivity
    field_simp
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (((1 + x) ^ 5)⁻¹) x :=
    fun x hx => hder' x (le_of_lt hx)
  have hcont : ContinuousWithinAt g (Ici 0) 0 :=
    (hder' 0 le_rfl).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ ((1 + x) ^ 5)⁻¹ := by
    intro x hx
    have : (0:ℝ) < x := hx
    positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => (1 + y) ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have h2 := (tendsto_inv_atTop_zero.comp h1).div_const 4 |>.neg
    simpa [g, Function.comp_def] using h2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hder hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hpos hlim]
  simp [g]
end GlobalTheory.ProdNormSum

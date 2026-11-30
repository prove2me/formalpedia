-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.second_pointwise_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:45:48.15692+00:00
-- url     : https://prove2.me/submissions/c58a7ecc-3b34-40cf-8acc-b59b1f386f89

import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Theorems.hex_59.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_first_pointwise_bound
import Theorems.hex_5e.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_KH_pos
import Theorems.hex_22.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_le_inv
import Theorems.hex_a6.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_nonneg
import Theorems.hex_79.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_inv_mem_G
import Theorems.hex_b1.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_rpow_inv_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution (hCG : IsClosedSubgroup (GV k r)) (hL : ∀ g ∈ GV k r, 1 ≤ gN g) {a : ℝ} (ha : 0 ≤ a)
    {s y : Mat k r} (hs : s ∈ GV k r) (hy : y ∈ GV k r) {c1 c2 C1 C2 : ℝ}
    (h1 : c1 ≤ C1 * gN y ^ (-a)) (h2 : c2 ≤ C2 * gN (s⁻¹ * y) ^ (-a)) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    c1 * c2 ≤ C1 * C2 * KH k r ^ (a / 2) * KH k r ^ (a / 2) * (gN y ^ (-(a / 2)) * gN s ^ (-(a / 2))) := by
  have hK := KH_pos hCG hL
  have hsi : s⁻¹ ∈ GV k r := inv_mem_G hCG hs
  have h3 := first_pointwise_bound hCG hL ha hsi hy h1 h2 hc1 hc2 hC1 hC2
  have h4 : gN s⁻¹ ^ (-(a / 2)) ≤ KH k r ^ (a / 2) * gN s ^ (-(a / 2)) :=
    rpow_inv_le (by linarith [hL s hs]) hK (by linarith) (gN_le_inv hCG hs)
  have h5 : 0 ≤ gN y ^ (-(a / 2)) := Real.rpow_nonneg (gN_nonneg _) _
  have h6 : 0 ≤ C1 * C2 * KH k r ^ (a / 2) := mul_nonneg (mul_nonneg hC1 hC2) (Real.rpow_nonneg hK.le _)
  calc c1 * c2 ≤ C1 * C2 * KH k r ^ (a / 2) * (gN y ^ (-(a / 2)) * gN s⁻¹ ^ (-(a / 2))) := h3
    _ ≤ C1 * C2 * KH k r ^ (a / 2) * (gN y ^ (-(a / 2)) * (KH k r ^ (a / 2) * gN s ^ (-(a / 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h5) h6
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula

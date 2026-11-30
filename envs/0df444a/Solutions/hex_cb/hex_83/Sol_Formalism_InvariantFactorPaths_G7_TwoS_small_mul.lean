-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.TwoS.small_mul
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:35:59.739825+00:00
-- url     : https://prove2.me/submissions/54043a1c-298d-469b-aa6f-1cd873193a8d

import Mathlib
import Definitions.hex_28.hex_74.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_CyclicPowerClassOfExpEquiv
import Definitions.hex_a5.hex_0f.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartB
import Definitions.hex_14.hex_e6.Def_Lemmata_GeneralBFactRightExtra_Imports
import Definitions.hex_8d.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremSFromKOneOf
import Theorems.hex_e3.hex_27.Thm_Formalism_DworkPowerSeriesWeights_low_subst_of_low
import Theorems.hex_04.hex_62.Thm_Formalism_DworkPowerSeriesWeights_norm_finsum_le_of
import Theorems.hex_7e.hex_b0.Thm_Formalism_FG_IntegralSubstitution_integralSubstV
import Theorems.hex_4b.hex_5e.Thm_Formalism_FG_IntegralSubstitution_integral_mul
import Theorems.hex_e0.hex_6b.Thm_Formalism_FG_IntegralSubstitution_integral_one
import Theorems.hex_a6.hex_eb.Thm_Formalism_FG_IntegralSubstitution_integral_pow
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral mvExp low_subst_of_low norm_finsum_le_of)
open Formalism.FG.SolveVAux (Low low_pow low_one_iff)
open Formalism.FG.IntegralSubstitution (integral_mul integral_pow integral_one integralSubstV)
open Formalism.InvariantFactorPaths.G7.TwoS
variable {K ι : Type} [NormedField K] [IsUltrametricDist K]
namespace Formalism.InvariantFactorPaths.G7.TwoS
theorem _root_.solution {c : ℝ} (hc : 0 ≤ c) {a h : MvPowerSeries ι K} (ha : Integral a)
    (hh : ∀ n, ‖MvPowerSeries.coeff n h‖ ≤ c) (n : ι →₀ ℕ) :
    ‖MvPowerSeries.coeff n (a * h)‖ ≤ c := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun x _ => ?_
  rw [norm_mul]
  calc ‖MvPowerSeries.coeff x.1 a‖ * ‖MvPowerSeries.coeff x.2 h‖ ≤ 1 * c :=
        mul_le_mul (ha _) (hh _) (norm_nonneg _) zero_le_one
    _ = c := one_mul c
end Formalism.InvariantFactorPaths.G7.TwoS

-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.TwoS.cg_frob_sum
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:58:11.637308+00:00
-- url     : https://prove2.me/submissions/affd9c98-41d7-4fc7-978e-348d0f173e03

import Mathlib
import Definitions.hex_28.hex_74.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_CyclicPowerClassOfExpEquiv
import Definitions.hex_a5.hex_0f.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartB
import Definitions.hex_14.hex_e6.Def_Lemmata_GeneralBFactRightExtra_Imports
import Definitions.hex_8d.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremSFromKOneOf
import Theorems.hex_ef.hex_39.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_sum
import Theorems.hex_56.hex_99.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_refl
import Theorems.hex_85.hex_19.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_trans
import Theorems.hex_28.hex_63.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_add
import Theorems.hex_c8.hex_b1.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_frob_add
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
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hn : ‖(p : K)‖ = (p : ℝ)⁻¹) {α : Type} (s : Finset α)
    (F : α → MvPowerSeries ι K) (h : ∀ a ∈ s, Integral (F a)) :
    Cg p ((∑ a ∈ s, F a) ^ p) (∑ a ∈ s, F a ^ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [zero_pow hp.ne_zero] using cg_refl p (0 : MvPowerSeries ι K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ∀ b ∈ s, Integral (F b) := fun b hb => h b (Finset.mem_insert_of_mem hb)
    exact cg_trans (cg_frob_add hp hn (h a (Finset.mem_insert_self a s)) (integral_sum _ _ hs))
      (cg_add (cg_refl p _) (ih hs))
end Formalism.InvariantFactorPaths.G7.TwoS

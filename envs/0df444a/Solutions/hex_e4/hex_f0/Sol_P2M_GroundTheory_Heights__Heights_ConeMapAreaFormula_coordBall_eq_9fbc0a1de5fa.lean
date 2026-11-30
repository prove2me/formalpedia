-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeMapAreaFormula_coordBall_eq_9fbc0a1de5fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T03:33:01.376236+00:00
-- url     : https://prove2.me/submissions/3c02f4cf-7dd6-4b32-85ac-fdd37c0d1343

import Mathlib
import Definitions.hex_4f.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeMapAreaOne
import Definitions.hex_c5.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsAreaFormulaInj
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralMass
import Definitions.hex_40.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFrameJacobianSum
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_b5.hex_af.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VolumePreservingUncurry
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Theorems.hex_be.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_norm_zeroExt_611dca0a2c09


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Module
open scoped ENNReal NNReal ComplexOrder
open GroundTheory.Heights₂.Heights.ConeMapAreaFormula
namespace GroundTheory.Heights₂.Heights.ConeMapAreaFormula
theorem _root_.solution (m k : ℕ) :
    {y : EuclideanSpace ℂ (Fin (m + k)) | ‖y‖ < 1 ∧ ∀ j : Fin (m + k), m ≤ (j : ℕ) → y j = 0} =
      zeroExt m k '' Metric.ball 0 1 := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨hy, hz⟩
    refine ⟨WithLp.toLp 2 fun i => y (Fin.castAdd k i), ?_, ?_⟩
    · rw [← norm_zeroExt m k]
      convert hy using 2
      ext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [zeroExt]
      · simp [zeroExt, hz (Fin.natAdd m i) (by simp)]
    · ext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [zeroExt]
      · simp [zeroExt, hz (Fin.natAdd m i) (by simp)]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by rwa [norm_zeroExt], fun j hj => ?_⟩
    revert hj
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · intro hi
      simp at hi
      omega
    · intro _
      simp [zeroExt]
end GroundTheory.Heights₂.Heights.ConeMapAreaFormula

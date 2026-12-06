-- Prove2me | solution 1 for GlobalTheory.SigmaAdd.add_entire
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:38:15.577638+00:00
-- url     : https://prove2.me/submissions/ec0d0d71-e6e1-48a9-bf00-35d49e0ea0c9

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_0a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusOneDatumModelLatticeAlgebraicData
import Definitions.hex_a7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeColumnsModelParameterSeries
import Definitions.hex_51.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MvPowerSeriesThreeEqZeroOfSubstLines
import Definitions.hex_ad.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarAdditionFormulaPadicModelParameter
import Theorems.hex_d2.hex_09.Thm_GlobalTheory_EvenTheta_IsLat_dense_compl
import Theorems.hex_b2.hex_c7.Thm_GlobalTheory_EvenTheta_IsLat_differentiable
import Theorems.hex_e1.hex_5e.Thm_GlobalTheory_EvenTheta_IsLat_differentiable_sqTh
import Theorems.hex_6a.hex_7c.Thm_GlobalTheory_EvenTheta_IsLat_sg_eq_zero
import Theorems.hex_31.hex_13.Thm_GlobalTheory_EvenTheta_IsLat_sqTh_eq
import Theorems.hex_99.hex_a0.Thm_GlobalTheory_EvenTheta_IsLat_sqTh_sub
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SigmaAdd
open PowerSeries
theorem solution {Λ : AddSubgroup ℂ} (h : IsLat Λ) {v : ℂ} (hv : v ∉ Λ) (z w : ℂ) :
    sgStar Λ (z + w) * sgStar Λ (z - w) =
      sgStar Λ z * sgStar Λ z * sqTh Λ v w - sgStar Λ w * sgStar Λ w * sqTh Λ v z := by
  have h1 := (h.differentiable_sqTh v).continuous
  have h3 := h.differentiable.continuous
  refine congrFun (Continuous.ext_on h.dense_compl
    (f := fun z => sgStar Λ (z + w) * sgStar Λ (z - w))
    (g := fun z => sgStar Λ z * sgStar Λ z * sqTh Λ v w - sgStar Λ w * sgStar Λ w * sqTh Λ v z)
    (by fun_prop) (by fun_prop) fun z hz => ?_) z
  beta_reduce
  have h0 := (h.sg_eq_zero z).not.2 hz
  have e : sgStar Λ (z + w) * sgStar Λ (z - w) = sgStar Λ z ^ 2 * sqTh Λ z w := by
    rw [sqTh]; field_simp
  rw [e, h.sqTh_sub hz hv w, h.sqTh_eq hv hz]
  ring

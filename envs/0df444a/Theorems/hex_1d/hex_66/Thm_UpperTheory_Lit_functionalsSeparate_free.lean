-- Prove2me | Theorems.hex_1d.hex_66.Thm_UpperTheory_Lit_functionalsSeparate_free
-- name    : UpperTheory.Lit.functionalsSeparate_free
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:48:57.99141+00:00
-- url     : https://prove2.me/theorems/1d66342f-6401-5a76-8e67-d069298e27a2
-- title:
--   Lit: functionals Separate free
-- statement:
--   The Lit construction uses the functionals Separate free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RealBranch.lean#L237-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RealBranch.lean#L237-L239

import Definitions.hex_22.hex_8b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchInput
import Definitions.hex_b1.hex_53.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FunctionalsSeparateFromRealInput
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_6e.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_Occ
import Definitions.hex_fa.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_SeedBaseCases_SeedBOf
import Definitions.hex_f1.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_SchurFiniteDimensionality_IsFdOfSchurK
import Definitions.hex_3d.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_HolomorphicMoments_MomentHigherEstimateHolds
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_b7.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigOfLow
import Definitions.hex_a3.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMatrixCoefficientIntertwiner
import Definitions.hex_84.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_RealBranch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit

theorem UpperTheory.Lit.functionalsSeparate_free (P : GlobalTheory.FunPr.Hypotheses₂) (hH : GlobalTheory.Hk3.HoweUnram)
    (hSW : GlobalTheory.Published.SiegelWeilUnitaryConvergent) : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.FunctionalsSeparate := by sorry

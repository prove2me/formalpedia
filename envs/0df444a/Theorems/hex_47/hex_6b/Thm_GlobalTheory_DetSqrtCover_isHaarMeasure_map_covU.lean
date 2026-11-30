-- Prove2me | Theorems.hex_47.hex_6b.Thm_GlobalTheory_DetSqrtCover_isHaarMeasure_map_covU
-- name    : GlobalTheory.DetSqrtCover.isHaarMeasure_map_covU
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:17:11.96622+00:00
-- url     : https://prove2.me/theorems/476b3692-c504-5cc6-96a8-fc0fa75f5a68
-- title:
--   Det Sqrt Cover: is Haar Measure map cov U
-- statement:
--   The Det Sqrt Cover construction uses the is Haar Measure map cov U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGrpDataMapHaar.lean#L176-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGrpDataMapHaar.lean#L176-L183

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Theorems.hex_10.hex_a2.Thm_GlobalTheory_RealPar_SqInt_isHaarMeasure_map_covU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory Matrix
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.DetSqrtCover
variable {p q : ℕ}

theorem GlobalTheory.DetSqrtCover.isHaarMeasure_map_covU (T : GrpData p q) : (T.haar.map T.covU).IsHaarMeasure := by sorry

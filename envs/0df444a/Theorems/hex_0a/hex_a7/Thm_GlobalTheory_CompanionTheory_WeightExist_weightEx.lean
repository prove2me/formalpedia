-- Prove2me | Theorems.hex_0a.hex_a7.Thm_GlobalTheory_CompanionTheory_WeightExist_weightEx
-- name    : GlobalTheory.CompanionTheory.WeightExist.weightEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:53:14.437478+00:00
-- url     : https://prove2.me/theorems/0aa70488-8e4c-555e-a191-915f7adfc63f
-- title:
--   Weight Exist: weight Ex
-- statement:
--   The Weight Exist construction uses the weight Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightEx.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightEx.lean#L11-L12

import Mathlib
import Definitions.hex_a8.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_GalStepOfHyp
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicWeightOfAutomorphicDefiniteUnitarStatement
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_55.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAtStatement
import Definitions.hex_fc.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightExist

theorem GlobalTheory.CompanionTheory.WeightExist.weightEx : PositivityTheory.Rg.BcB.F.WeightEx := by sorry

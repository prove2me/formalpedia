-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.ibp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:48.094626+00:00
-- url     : https://prove2.me/submissions/64e31536-1639-4afc-863a-e96d2a1b9259

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_73.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodularStatement
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
import Theorems.hex_4b.hex_ba.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_ibp_of
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_T_general_linear_group_unimodular
import Theorems.hex_c2.hex_b7.Thm_GlobalTheory_T_length_function_facts_hold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution : GlobalTheory.CompanionTheory.RCalc.IBP :=
  GlobalTheory.CompanionTheory.RCalc.ByParts.ibp_of GlobalTheory.T.length_function_facts_hold GlobalTheory.T.general_linear_group_unimodular
end GlobalTheory.CompanionTheory.RCalc

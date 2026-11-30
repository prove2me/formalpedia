-- Prove2me | Theorems.hex_3c.hex_c4.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_isUnit_det_of_inG
-- name    : PositivityTheory.Rg.Sw.HSt.LoweringDerivative.isUnit_det_of_inG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:17:57.736357+00:00
-- url     : https://prove2.me/theorems/3cc4a50b-33f4-5569-b932-6d56969c4a7e
-- title:
--   Lowering Derivative: is Unit det of in G
-- statement:
--   The Lowering Derivative construction uses the is Unit det of in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/InverseFirstBlockEqConjTranspose.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/InverseFirstBlockEqConjTranspose.lean#L33-L34

import Definitions.hex_32.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperatorsAlt
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_79.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_InGBlocks
import Definitions.hex_a0.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_InverseFirstBlockEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.LoweringDerivative.isUnit_det_of_inG {x : M2 n} (hx : InG x) : IsUnit x.det := by sorry

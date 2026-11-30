-- Prove2me | Theorems.hex_01.hex_15.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_normSq_det_first_block_pos
-- name    : PositivityTheory.Rg.Sw.HSt.LoweringDerivative.normSq_det_first_block_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:18:30.369072+00:00
-- url     : https://prove2.me/theorems/01157ddb-3fa1-5a3c-b3ea-822975f9e6af
-- title:
--   Lowering Derivative: norm Sq det first block pos
-- statement:
--   The Lowering Derivative construction uses the norm Sq det first block pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/LoweringDerivativeVacuum.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/LoweringDerivativeVacuum.lean#L25-L26

import Definitions.hex_a4.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContDiffOnInverseFirstBlock
import Definitions.hex_cd.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
import Theorems.hex_09.hex_c0.Thm_Formalism_MainNotions_PrimeDegreeVariant_normSq_det_first_block_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Polynomial
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.LoweringDerivative.normSq_det_first_block_pos {x : M2 n} (hx : InG x) : 0 < Complex.normSq (u1 x).det := by sorry

-- Prove2me | Theorems.hex_31.hex_c8.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_lt1
-- name    : PositivityTheory.Rg.Sw.HSt.LoweringDerivative.lt1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:38:12.960127+00:00
-- url     : https://prove2.me/theorems/31c8d7db-2a05-508f-9eeb-867b4744d415
-- title:
--   Lowering Derivative: lt1
-- statement:
--   The Lowering Derivative construction uses the lt1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/LoweringDerivativeVacuum.lean#L68-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/LoweringDerivativeVacuum.lean#L68-L114

import Definitions.hex_a4.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContDiffOnInverseFirstBlock
import Definitions.hex_cd.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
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
set_option backward.isDefEq.respectTransparency false

theorem PositivityTheory.Rg.Sw.HSt.LoweringDerivative.lt1 : LoweringDerivativeVacuum := by sorry

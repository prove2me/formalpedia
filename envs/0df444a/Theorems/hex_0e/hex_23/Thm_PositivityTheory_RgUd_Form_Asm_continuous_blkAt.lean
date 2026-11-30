-- Prove2me | Theorems.hex_0e.hex_23.Thm_PositivityTheory_RgUd_Form_Asm_continuous_blkAt
-- name    : PositivityTheory.RgUd.Form.Asm.continuous_blkAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:03.335187+00:00
-- url     : https://prove2.me/theorems/0e234629-9163-52ac-abf8-87c44aa34ba3
-- title:
--   Asm: continuous blk At
-- statement:
--   The Asm construction uses the continuous blk At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L77-L87

import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
import Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.Asm.continuous_blkAt [IsTopologicalRing k] (n N : ℕ) (h : n ≤ N) : Continuous (blkAt k n N h) := by sorry

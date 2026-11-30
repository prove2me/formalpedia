-- Prove2me | solution 1 for GlobalTheory.Core.Rk.colTo_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:16:47.535721+00:00
-- url     : https://prove2.me/submissions/cc9b3fc5-b16a-4497-8d09-1157dd88af55

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
variable {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc)
namespace GlobalTheory.Core.Rk
theorem _root_.solution (j : ℕ) : colTo C (j + 1) = (C.Klin j).comp (colTo C j) := rfl
end GlobalTheory.Core.Rk

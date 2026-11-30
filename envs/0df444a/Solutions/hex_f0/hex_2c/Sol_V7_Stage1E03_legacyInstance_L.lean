-- Prove2me | solution 1 for V7.Stage1E03.legacyInstance_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:33:10.942725+00:00
-- url     : https://prove2.me/submissions/ee2f9017-8f27-4d8b-a4cd-01b84f86a56c

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.semanticsPropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps : ℝ) (heps : 0 < eps)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0)) :
    (legacyInstance inst eps heps hG).L = inst.L := rfl
end V7.Stage1E03

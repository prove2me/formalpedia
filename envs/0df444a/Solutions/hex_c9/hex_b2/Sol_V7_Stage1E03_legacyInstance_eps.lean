-- Prove2me | solution 1 for V7.Stage1E03.legacyInstance_eps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:33:43.70657+00:00
-- url     : https://prove2.me/submissions/61604b8c-ec43-4b27-bf16-ba22d592eb2a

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
    (legacyInstance inst eps heps hG).eps = eps := rfl
end V7.Stage1E03

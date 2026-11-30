-- Prove2me | solution 1 for V7.normingDirection_eq_anchorNormingVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:50:31.869628+00:00
-- url     : https://prove2.me/submissions/16a62dab-5bbc-4b00-bd01-37b20cdcfa24

import Definitions.hex_85.hex_6b.Def_V7_ControllerStatements
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution (q : ℝ) (g : Point d) :
    normingDirection q g = O3.anchorNormingVector q g := rfl
end V7

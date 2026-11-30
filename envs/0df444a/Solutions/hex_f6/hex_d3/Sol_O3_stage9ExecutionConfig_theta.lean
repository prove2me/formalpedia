-- Prove2me | solution 1 for O3.stage9ExecutionConfig_theta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:50.867591+00:00
-- url     : https://prove2.me/submissions/98c9ba6b-0067-40ae-98ce-f91a1bf916be

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution {d : ℕ} (n i : ℕ)
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) :
    (stage9ExecutionConfig n oracle M U).theta i = stage9Theta n i := rfl
end O3

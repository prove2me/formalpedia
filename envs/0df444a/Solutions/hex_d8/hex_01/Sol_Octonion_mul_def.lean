-- Prove2me | solution 1 for Octonion.mul_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:43:02.874818+00:00
-- url     : https://prove2.me/submissions/58e7d13f-f412-4f9c-903f-675b663a1cbd

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace

set_option autoImplicit true
open Octonion
namespace Octonion
theorem _root_.solution (x y : Octonion) : x * y = mul x y := rfl
end Octonion

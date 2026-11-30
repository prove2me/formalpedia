-- Prove2me | solution 1 for ColomboGeneralK2.Odd.prefixOrderEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:50.939477+00:00
-- url     : https://prove2.me/submissions/81f13c0a-4ce7-4cd1-a73e-d968aa967b07

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {a b n : Nat} (e : Fin (a + b) ↪o Fin n)
    (i : Fin a) : prefixOrderEmb e i = e (Fin.castAdd b i) := by
  rfl
end ColomboGeneralK2.Odd

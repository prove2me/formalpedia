-- Prove2me | solution 1 for ColomboGeneralK2.Odd.pairedSplitNonnegative_of_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:56.042911+00:00
-- url     : https://prove2.me/submissions/6b88a591-9203-41ce-8aa8-001eb71f725f

import Definitions.hex_7d.hex_3f.Def_ColomboGeneralK2_OddCriticalSplit
import Definitions.hex_44.hex_9a.Def_ColomboGeneralK2_OddDegreeZeroBoundary
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Definitions.hex_27.hex_e4.Def_ColomboGeneralK2_OddMVP1Endgame
import Definitions.hex_f1.hex_6f.Def_ColomboGeneralK2_OddMainTheorem
import Theorems.hex_e3.hex_3d.Thm_ColomboGeneralK2_Odd_pairedSplitNonnegative_critical
import Theorems.hex_ff.hex_2a.Thm_ColomboGeneralK2_Odd_pairedSplitNonnegative_of_base


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m p : Nat}
    (hm : 2 ≤ m) (hmp : m - 2 ≤ p)
    {x : Fin (2 * m) → Real} (hx : StrictMono x) :
    PairedSplitNonnegative p x :=
  pairedSplitNonnegative_of_base
    (pairedSplitNonnegative_critical hm hx) hmp
end ColomboGeneralK2.Odd

-- Prove2me | solution 1 for ColomboGeneralK2.Odd.odd_pfaffian_sign_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:16.920943+00:00
-- url     : https://prove2.me/submissions/383c5d77-effc-42d5-9deb-e8209709b0b2

import Definitions.hex_ae.hex_f7.Def_ColomboGeneralK2_OddBetaDeBruijn
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
import Definitions.hex_0c.hex_78.Def_ColomboGeneralK2_OddCentralStrictness
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
import Definitions.hex_27.hex_e4.Def_ColomboGeneralK2_OddMVP1Endgame
import Theorems.hex_4a.hex_9b.Thm_ColomboGeneralK2_Odd_odd_pfaffian_sign_of_paired_split

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m r : Nat}
    (x : Fin (2 * m) → Real) :
    OddPfaffianSignTarget r x := by
  intro hm hmr hx hSplit
  exact odd_pfaffian_sign_of_paired_split hm hmr hx hSplit
end ColomboGeneralK2.Odd

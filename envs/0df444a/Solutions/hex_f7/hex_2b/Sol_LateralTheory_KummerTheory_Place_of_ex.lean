-- Prove2me | solution 1 for LateralTheory.KummerTheory.Place_of_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:49:53.058632+00:00
-- url     : https://prove2.me/submissions/b3a834c3-ebf9-48f3-89d2-9c54b1f018ce

import Definitions.hex_8a.hex_73.Def_Development_EtaleCohomology_KummerTheory_PlacePf
import Definitions.hex_95.hex_cf.Def_Development_EtaleCohomology_KummerTheory_PlacePfVal
import Theorems.hex_89.hex_06.Thm_LateralTheory_KummerTheory_ValAIC_of
import Theorems.hex_cf.hex_d0.Thm_LateralTheory_KummerTheory_Place_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC Polynomial
namespace LateralTheory.KummerTheory
theorem _root_.solution (h : LateralTheory.KummerTheory.PlaceEx) : LateralTheory.KummerTheory.Place :=
  LateralTheory.KummerTheory.Place_of h LateralTheory.KummerTheory.ValAIC_of
end LateralTheory.KummerTheory

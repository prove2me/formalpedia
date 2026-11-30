-- Prove2me | solution 1 for LateralTheory.E.LeafShIsoPf.Glue.LeafShIso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:05:57.422993+00:00
-- url     : https://prove2.me/submissions/7b1f13c0-b234-4d2c-8611-c44a61b166b2

import Definitions.hex_53.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafSheafIsoOf
import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Theorems.hex_fe.hex_e7.Thm_LateralTheory_E_LeafShIsoPf_LeafShIso_of
import Theorems.hex_a0.hex_5b.Thm_LateralTheory_E_LeafShIsoPf_Sh_LeafSheafIso_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafShIsoPf LateralTheory.E.LeafShIsoPf.Glue
open LateralTheory.E.LeafDegCut LateralTheory.E.LeafShIsoPf LateralTheory.E.LeafShIsoPf.Sh
namespace LateralTheory.E.LeafShIsoPf.Glue
theorem _root_.solution (hL : EtaleDerivedDegreeZeroHomologyLocallyLifts) (hK : EtaleDerivedDegreeZeroHomologyKernelLocallyVanishes) (hR : LeafSecRep) : LeafShIso :=
  LateralTheory.E.LeafShIsoPf.LeafShIso_of hL hK (LeafSheafIso_of hR)
end LateralTheory.E.LeafShIsoPf.Glue

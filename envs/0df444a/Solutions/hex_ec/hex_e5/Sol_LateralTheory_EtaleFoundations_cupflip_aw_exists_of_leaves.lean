-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.cupflip_aw_exists_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:24.012037+00:00
-- url     : https://prove2.me/submissions/123de12c-b3d8-4fcd-a72d-794b827c2f3c

import Definitions.hex_2b.hex_c7.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPf
import Definitions.hex_bb.hex_8e.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPfCochain
import Theorems.hex_bc.hex_b3.Thm_LateralTheory_EtaleFoundations_cupflip_aw_cochain_of
import Theorems.hex_6a.hex_13.Thm_LateralTheory_EtaleFoundations_cupflip_sub_res_holds
import Theorems.hex_33.hex_60.Thm_LateralTheory_EtaleFoundations_cupflip_ev_res_holds
import Theorems.hex_54.hex_e8.Thm_LateralTheory_EtaleFoundations_cupflip_aw_exists_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hm : cupflip_ev_mk) (hl : cupflip_aw_leibniz) :
    cupflip_aw_exists :=
  cupflip_aw_exists_of (cupflip_aw_cochain_of hm cupflip_ev_res_holds cupflip_sub_res_holds) hl
end LateralTheory.EtaleFoundations

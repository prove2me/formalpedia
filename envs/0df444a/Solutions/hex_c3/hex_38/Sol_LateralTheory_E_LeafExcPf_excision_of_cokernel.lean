-- Prove2me | solution 1 for LateralTheory.E.LeafExcPf.excision_of_cokernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:13:55.801139+00:00
-- url     : https://prove2.me/submissions/b253b05e-f1db-401b-a802-a8db3e00298a

import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
import Theorems.hex_8c.hex_f8.Thm_LateralTheory_E_LeafExcPf_LeafConePush_of
import Theorems.hex_00.hex_38.Thm_LateralTheory_E_LeafExcPf_excision_of_conePush


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
namespace LateralTheory.E.LeafExcPf
theorem _root_.solution (hRel : LateralTheory.E.t_E6Cut.LeafRel) (hSq : LeafSq) (hCok : LeafCokIso) :
    LateralTheory.E.t_E6Cut.LeafExc :=
  excision_of_conePush hRel hSq (LeafConePush_of hCok)
end LateralTheory.E.LeafExcPf

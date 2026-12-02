-- Prove2me | solution 1 for P2M_LateralTheory_E_ULAStalkPf_ULAStalk_of__0a68352bb78e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:49:22.112326+00:00
-- url     : https://prove2.me/submissions/25fae126-bc84-4ee3-a46d-90062d1a4db0

import Definitions.hex_ef.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks_PolyPO
import Definitions.hex_24.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks_FracOf
import Definitions.hex_a0.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks_ULAStalkOf
import Theorems.hex_5b.hex_2c.Thm_LateralTheory_E_ULAStalkPf_ULAStalk_of
import Theorems.hex_3e.hex_b4.Thm_LateralTheory_E_ULAStalkPf_fracOf
import Theorems.hex_d2.hex_e7.Thm_LateralTheory_E_ULAStalkPf_polyPO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.ULAStalkPf
namespace LateralTheory.E.ULAStalkPf
theorem _root_.solution (hI : IntClos) (hT : SHTensor) (hA : AICSH) (hE : SHEqv) (hC3 : EtaleBaseChangeFractionFieldIndEtaleOverPolynomial)
    (p2 : IECob) (p3 : FracAIC) : ULAStalk :=
  ULAStalk_of hI hT hA hE hC3 polyPO p2 p3 fracOf
end LateralTheory.E.ULAStalkPf

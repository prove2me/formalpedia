-- Prove2me | solution 1 for LateralTheory.E.AlgResPropsPf.AlgResProps_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:40:14.229222+00:00
-- url     : https://prove2.me/submissions/e07febaa-8ccf-466e-9b18-cab26c738739

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Theorems.hex_70.hex_2e.Thm_LateralTheory_E_AlgResPropsPf_cancel
import Theorems.hex_6f.hex_a5.Thm_LateralTheory_E_AlgResPropsPf_integral
import Theorems.hex_90.hex_64.Thm_LateralTheory_E_AlgResPropsPf_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.AlgResPropsPf
open LateralTheory.E.t_E3Cut
namespace LateralTheory.E.AlgResPropsPf
theorem _root_.solution (h1 : Comp) (h2 : Push) (h3 : EtAlg) : LateralTheory.E.t_E3Cut.AlgResProps :=
  ⟨fun f g hf hg => h1 f g hf hg, fun f g h => cancel f g h, fun f g u v h hf => h2 f g u v h hf,
    fun f h => h3 f h, fun f h => integral f h, fun A B _ _ _ S _ => loc A B S⟩
end LateralTheory.E.AlgResPropsPf

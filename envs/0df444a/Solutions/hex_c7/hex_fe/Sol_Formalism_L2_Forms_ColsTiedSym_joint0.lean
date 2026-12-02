-- Prove2me | solution 1 for Formalism.L2.Forms.ColsTiedSym.joint0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:53:41.387252+00:00
-- url     : https://prove2.me/submissions/df35f8d7-55e5-4d28-a350-1dca2def01b6

import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Forms
namespace ColsTiedSym
theorem _root_.solution {D : D7} (C : ColsTiedSym D) (u : D.what₂.Word) :
    Joint0 C.herm.base.lev0 u (C.forms u).to0 := C.car0 u
end ColsTiedSym
end Formalism.L2.Forms

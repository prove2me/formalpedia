-- Prove2me | solution 1 for Formalism.L2.Herm.FullTiedS.base_model_level_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:10:38.32815+00:00
-- url     : https://prove2.me/submissions/2205de0b-fb77-4e47-8640-031585141083

import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym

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
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Herm
namespace FullTiedS
theorem _root_.solution {D : D7} (X : FullTiedS D) : X.to0.lev0 = X.base.lev0 := rfl
end FullTiedS
end Formalism.L2.Herm

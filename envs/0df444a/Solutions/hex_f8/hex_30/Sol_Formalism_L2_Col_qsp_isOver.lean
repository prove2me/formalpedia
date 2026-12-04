-- Prove2me | solution 1 for Formalism.L2.Col.qsp_isOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:37:21.803863+00:00
-- url     : https://prove2.me/submissions/87577cb5-fb93-4a64-b66a-0330660993ec

import Definitions.hex_73.hex_08.Def_Formalism_LocalToGlobal_Columns_TiedGlSplit
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_67.hex_90.Def_Formalism_LocalToGlobal_Columns_TwQSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : Formalism.BasicNotions.CMData F E)
namespace Formalism.L2.Col
theorem _root_.solution (P : Pl E) : IsOver (underPl F P) P := rfl
end Formalism.L2.Col

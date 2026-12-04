-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.norm_bound_of_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:22:01.625876+00:00
-- url     : https://prove2.me/submissions/dd64342a-e308-4802-a782-499f6315f582

import Definitions.hex_8b.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClassesFrames
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_25.hex_9e.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClasses
import Theorems.hex_25.hex_98.Thm_Formalism_L2_GlobalTheoryTheory_Br_framesAt
import Theorems.hex_a9.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_Br_norm_bound_of_classes_frames
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {D : D7}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (h1 : ClassMapInjective) (h2 : StabiliserMapBijective) (hC : NormClsAt) : NormBoundAtInfinity :=
  norm_bound_of_classes_frames h1 h2 framesAt hC
end Formalism.L2.GlobalTheoryTheory.Br

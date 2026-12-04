-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.hform_crdP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:00:47.318302+00:00
-- url     : https://prove2.me/submissions/d84ae5c7-0614-4742-9395-4bd689990c3a

import Definitions.hex_5d.hex_f5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_RestrictionSymmetric
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_8d.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_HformSmulRightB
import Theorems.hex_12.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_reindexB
import Theorems.hex_4a.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_frame
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (v w : D.sp.X'.V) :
    hform (sigD D : D.host.E →+* D.host.E) (gramP D) (crdP D v) (crdP D w) = D.sp.X'.hT v w := by
  letI := D.host.cmStar
  have e : ∀ x, crdP D x = D.sp.X'.frame.equivFun x ∘ (finCongr (rankP D)).symm := fun x => rfl
  rw [e, e]
  unfold gramP
  rw [hform_reindexB, hform_frame]
end Formalism.L2.GlobalTheoryTheory.Br

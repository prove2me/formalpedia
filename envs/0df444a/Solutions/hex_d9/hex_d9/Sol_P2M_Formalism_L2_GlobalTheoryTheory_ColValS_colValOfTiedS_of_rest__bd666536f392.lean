-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_of_rest__bd666536f392
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:13:55.394256+00:00
-- url     : https://prove2.me/submissions/4dec46b3-b76c-4634-9d68-93d64c57e2b5

import Definitions.hex_e3.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_ClassesLevelZeroNonempty
import Definitions.hex_95.hex_5c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValOfTiedSOfRest
import Theorems.hex_c5.hex_88.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colBase_of_sym
import Theorems.hex_1a.hex_77.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_of_rest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution
    (h : ∀ D : D7, Formalism.L2.Forms.ColsTiedSym D → Formalism.MainNotions.flipTwoThree.adm3 D → ∀ u : D.what₂.Word,
      ∃ rho : D.what₂.Tau → (D.host.E →+* D.what₂.LL), ∀ B : ColBase D u, B.rho = rho → ColRest B) :
    Formalism.MainNotions.RT.ColumnValuationFromTwistCompatibility := by
  refine colValOfTiedS_of_rest fun D F ha u => ?_
  obtain ⟨rho, hr⟩ := h D F ha u
  obtain ⟨B, hB⟩ := colBase_of_sym F u rho
  exact ⟨B, hr B hB⟩
end Formalism.L2.GlobalTheoryTheory.ColValS

-- Prove2me | solution 1 for Formalism.L2.SG.Pf.term_equivalence_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:36.705015+00:00
-- url     : https://prove2.me/submissions/124edced-c220-4245-b77d-a76bca48e8e3

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Theorems.hex_57.hex_1e.Thm_Formalism_L2_SG_Pf_double_coset_equivalence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (u u' : D.what₂.Word) : TermEqIff D u u' :=
  fun F0 Λ _ => double_coset_equivalence Λ (lf D F0) _
end Formalism.L2.SG.Pf

-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InSRelevantW.termInSRel_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:52:12.512224+00:00
-- url     : https://prove2.me/submissions/bdb4e6d8-32ea-4ae0-ab1a-58994ab139e2

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
import Theorems.hex_4a.hex_8f.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_relevant_of_inSF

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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InSRelevantW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.InSRelevantW
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) : TermInSRel D u u' := by
  intro F0 Λ hΛ x hx
  exact relevant_of_inSF _ hx
end PI.UnitaryGroupMassFormula.InSRelevantW

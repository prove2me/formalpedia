-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IdCellInSW.termIdIffInS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:50:45.248169+00:00
-- url     : https://prove2.me/submissions/5db4f6ed-dd99-4e77-8083-063d1560ab0a

import Mathlib
import Definitions.hex_16.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_AlgIdentity
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_55.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TermIdIffInSOf
import Theorems.hex_8b.hex_6e.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_isIdF_of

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IdCellInSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.IdCellInSW
theorem _root_.solution (D : D7) (hθ : TraceOne D) (u u' : D.what₂.Word) : TermIdIffInS D u u' := by
  intro F0 Λ hΛ x _ hin
  exact isIdF_of D hθ F0 Λ hΛ x.1 x.2 hin
end PI.UnitaryGroupMassFormula.IdCellInSW

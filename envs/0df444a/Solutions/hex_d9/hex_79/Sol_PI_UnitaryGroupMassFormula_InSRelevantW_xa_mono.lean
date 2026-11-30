-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InSRelevantW.xa_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:24:58.648711+00:00
-- url     : https://prove2.me/submissions/8a18ba0e-f97d-4586-89d5-ebddaa69dce3

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.InSRelevantW
theorem _root_.solution {T : E} (G : FlagG S r T) {a b : ℕ} (h : a ≤ b) : G.Xa a ≤ G.Xa b := Submodule.span_mono (Set.image_mono fun i hi => lt_of_lt_of_le hi h)
end PI.UnitaryGroupMassFormula.InSRelevantW

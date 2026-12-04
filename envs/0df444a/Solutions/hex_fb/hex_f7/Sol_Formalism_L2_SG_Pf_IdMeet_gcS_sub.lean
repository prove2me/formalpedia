-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdMeet.gcS_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:08:29.723985+00:00
-- url     : https://prove2.me/submissions/5114e385-f412-4621-9387-bdb2f7b1d84b

import Definitions.hex_f0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolSteps
import Definitions.hex_70.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolColPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.PoincareInHH.Cut
namespace Formalism.L2.SG.Pf.IdMeet
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter) (c : X.B.I.Gf) :
    ((GcS X u hK c : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) ⊆ X.NinfU u := by
  intro s hs
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hs
  exact (Subgroup.mem_prod.1 (Subgroup.mem_inf.1 hγ).2).1
end Formalism.L2.SG.Pf.IdMeet

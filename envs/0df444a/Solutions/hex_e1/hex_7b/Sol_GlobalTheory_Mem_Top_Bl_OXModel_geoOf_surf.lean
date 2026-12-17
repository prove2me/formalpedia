-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.OXModel.geoOf_surf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:06:58.265122+00:00
-- url     : https://prove2.me/submissions/5f630a9f-2e21-4ed7-9c9c-e0c7370787b0

import Mathlib
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_a4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLamAreShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.OXModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Top.Bl.OXModel
theorem _root_.solution {Q : ∀ D : D7, GlobalTheory.ShFam.KitClass D} {D : D7} {J} {X : DivX D} (h : geoOf Q D J X) :
    Nonempty X.Surf ∧ Nonempty X.SurfFp := by
  have e := h.2
  have e1 : X.Surf = GlobalTheory.ShFam.Pad.Surf := congrArg GlobalTheory.ShFam.Pad.SurfSt.Surf e
  have e2 : X.SurfFp = GlobalTheory.ShFam.Pad.SurfFp := congrArg GlobalTheory.ShFam.Pad.SurfSt.SurfFp e
  rw [e1, e2]
  exact ⟨inferInstance, inferInstance⟩
end GlobalTheory.Mem.Top.Bl.OXModel

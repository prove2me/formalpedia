-- Prove2me | solution 1 for Formalism.IndefR.Seed.Frm.frames_by_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:50:06.224716+00:00
-- url     : https://prove2.me/submissions/06ec10bf-6e9f-4bdb-97ee-da879777a811

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Definitions.hex_48.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FrmCase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Links Formalism.IndefR.Lev
variable {D : D7}
namespace Formalism.IndefR.Seed.Frm
theorem _root_.solution {T : Type} (hSD : FrmP.SDFramesExist D) (Pg Sd : Finset (Pl D.host.E)) (Q : T → Finset (Pl D.host.E)) :
    ∃ (ΛY : ∀ j, Submodule (𝓞 D.host.E) (Fin (Yc D j).rank → D.host.E))
      (ΛX : Submodule (𝓞 D.host.E) (Fin D.sp.X'.rank → D.host.E))
      (ΛV : ∀ i, Submodule (𝓞 D.host.E) (Fin (Vc D i).rank → D.host.E))
      (ΛW : ∀ i, Submodule (𝓞 D.host.E) (Fin (Wc D i).rank → D.host.E))
      (βY : ∀ j, GL (Fin (Yc D j).rank) (EAf D)) (βX : GL (Fin D.sp.X'.rank) (EAf D))
      (βV : ∀ i, GL (Fin (Vc D i).rank) (EAf D)) (βW : ∀ i, GL (Fin (Wc D i).rank) (EAf D)),
      SDFrames ΛY ΛX ΛV ΛW βY βX βV βW ∧ (FramesExist D Pg Sd Q → NormalClauses Pg Sd Q βY βW) := by
  by_cases h : FramesExist D Pg Sd Q
  · obtain ⟨ΛY, ΛX, ΛV, ΛW, βY, βX, βV, βW, h1, h2⟩ := h
    exact ⟨ΛY, ΛX, ΛV, ΛW, βY, βX, βV, βW, h1, fun _ => h2⟩
  · obtain ⟨ΛY, ΛX, ΛV, ΛW, βY, βX, βV, βW, h1⟩ := hSD
    exact ⟨ΛY, ΛX, ΛV, ΛW, βY, βX, βV, βW, h1, fun h' => absurd h' h⟩
end Formalism.IndefR.Seed.Frm

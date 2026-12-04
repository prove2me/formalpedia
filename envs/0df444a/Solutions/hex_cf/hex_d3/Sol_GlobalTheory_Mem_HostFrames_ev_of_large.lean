-- Prove2me | solution 1 for GlobalTheory.Mem.HostFrames.ev_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:27:44.266462+00:00
-- url     : https://prove2.me/submissions/a0d51abf-0a49-4b68-9e6b-34aa2fd4db71

import Mathlib
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.HostFrames
theorem _root_.solution (p : Ctx → Prop) (H : ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ y x0 : ℝ, ∀ K : Ctx,
    K.s.eps = eps → y ≤ K.cD → y ≤ K.ch → x0 ≤ K.s.x → p K) : Ev p := by
  refine ⟨1, one_pos, fun eps C8 he _ he' _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun C _ _ _ => ?_⟩⟩
  obtain ⟨y, x0, h⟩ := H eps he he'
  exact ⟨y, fun cD hcD => ⟨y, fun ch hch => ⟨x0, fun K _ k1 k2 k3 k4 => h K k3 (k1 ▸ hcD) (k2 ▸ hch) k4⟩⟩⟩
end GlobalTheory.Mem.HostFrames

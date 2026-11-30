-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.RKRoom.over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:55.001889+00:00
-- url     : https://prove2.me/submissions/ea2c357e-39cf-40ec-b587-c6616fbc0c3d

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_Core_Rk_PhiInt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
open GlobalTheory.Core.Rk.Pts
variable (F : Pts)
variable {F}
namespace GlobalTheory.Core.Rk.Pts
namespace RKRoom
theorem _root_.solution {ε : ℝ} {Tr : ℝ → D7 → Prop} (h : F.RKRoom ε) (hT : F.Within Tr) : F.RKRoomOver Tr ε := by
  obtain ⟨CR, CT, h⟩ := h
  obtain ⟨x₁, hT⟩ := hT
  exact ⟨CR, CT, h.mono x₁ fun x hx i u h => ⟨_, u, hT x hx i, SameWord.refl _ u, h.1, h.2⟩⟩
end RKRoom
end GlobalTheory.Core.Rk.Pts

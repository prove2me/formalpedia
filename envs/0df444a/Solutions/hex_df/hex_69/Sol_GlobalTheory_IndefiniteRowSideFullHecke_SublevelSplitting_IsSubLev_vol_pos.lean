-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.IsSubLev.vol_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:44:22.540641+00:00
-- url     : https://prove2.me/submissions/bbab2638-0656-4043-bd8e-f2ab86fb098c

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
namespace IsSubLev
theorem _root_.solution {V : HSp D} {J J' : Subgroup (Bridge.Gf V)} {vol : ℝ} (h : IsSubLev V J J' vol) :
    0 < vol ∧ vol ≤ 1 := by
  obtain ⟨_, h2, _, rfl⟩ := h
  have h1 : (1 : ℝ) ≤ ((J'.relIndex J : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
  exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ h1⟩
end IsSubLev
end GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting

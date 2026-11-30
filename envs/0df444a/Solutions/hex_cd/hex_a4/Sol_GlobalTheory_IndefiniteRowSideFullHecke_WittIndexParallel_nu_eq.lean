-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.WittIndexParallel.nu_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:07.57155+00:00
-- url     : https://prove2.me/submissions/8d5f7e92-6c91-4e4f-8179-57d8e432703c

import Mathlib
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WittIndexParallel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WittIndexParallel
open Formalism.BasicNotions Formalism.BasicNotions.TH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IndefiniteRowSideFullHecke.WittIndexParallel
theorem _root_.solution (m j : ℕ) : nu m j = (m - j) / 2 := by
  unfold nu
  split_ifs with h
  · obtain ⟨c, rfl⟩ : ∃ c, m = j + c + 1 := ⟨m - j - 1, by omega⟩
    have e : (((j + c + 1 : ℕ) : ℚ) - 1 - j) / 2 = (c : ℚ) / 2 := by push_cast; ring
    rw [e]
    apply le_antisymm
    · rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
      have : c ≤ (j + c + 1 - j) / 2 * 2 := by omega
      exact_mod_cast this
    · by_contra hlt
      have h1 : (c : ℚ) / 2 ≤ (⌈(c : ℚ) / 2⌉₊ : ℚ) := Nat.le_ceil _
      rw [div_le_iff₀ (by norm_num)] at h1
      have h2 : c ≤ ⌈(c : ℚ) / 2⌉₊ * 2 := by exact_mod_cast h1
      omega
  · omega
end GlobalTheory.IndefiniteRowSideFullHecke.WittIndexParallel

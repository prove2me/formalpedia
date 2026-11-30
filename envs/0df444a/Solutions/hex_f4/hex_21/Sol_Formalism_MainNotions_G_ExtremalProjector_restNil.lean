-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.restNil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:09:25.535887+00:00
-- url     : https://prove2.me/submissions/d30e05aa-edf9-4d1f-8483-cb238a1200f4

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
import Theorems.hex_4a.hex_31.Thm_Formalism_MainNotions_G_GLWeightTheory_findim_weights_bounded
import Theorems.hex_5e.hex_6a.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_rep_shifts_weights
import Theorems.hex_fe.hex_5b.Thm_Formalism_MainNotions_G_GLWeightTheory_operator_pow_shifts_weight
import Theorems.hex_7a.hex_1b.Thm_Formalism_MainNotions_G_GLWeightTheory_root_multiple_apply_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution : RestNil := by
  intro K V _ _ _ _ _ n E hE a b hab k hk
  have hs := gl_rep_shifts_weights hE
  obtain ⟨m, hm⟩ := findim_weights_bounded E
  have h1 : (E a b) ^ (2 * m + 1) = 0 := by
    have hle : (⊤ : Submodule K V) ≤ LinearMap.ker ((E a b) ^ (2 * m + 1)) := by
      rw [← hE.2.2]
      refine iSup_le fun ν x hx => ?_
      rw [LinearMap.mem_ker]
      by_contra h0
      have hx0 : weightSp E ν ≠ ⊥ := by
        intro hb
        rw [hb, Submodule.mem_bot] at hx
        exact h0 (by rw [hx, map_zero])
      have hw := operator_pow_shifts_weight hs a b ν (2 * m + 1) x hx
      have hw0 : weightSp E (ν + ((2 * m + 1 : ℕ) : ℤ) • rootW a b) ≠ ⊥ := by
        intro hb
        rw [hb, Submodule.mem_bot] at hw
        exact h0 hw
      have b1 := hm _ hx0 a
      have b2 := hm _ hw0 a
      rw [Pi.add_apply, root_multiple_apply_first a b hab] at b2
      rw [abs_le] at b1 b2
      push_cast at b2
      omega
    exact LinearMap.ker_eq_top.1 (top_le_iff.1 hle)
  have h2 : LinearMap.ker ((E a b) ^ k) = ⊤ := by
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hk,
      ← Module.End.ker_pow_eq_ker_pow_finrank_of_le (le_max_left (Module.finrank K V) (2 * m + 1)),
      pow_eq_zero_of_le (le_max_right _ _) h1]
    exact LinearMap.ker_zero
  exact LinearMap.ker_eq_top.1 h2
end Formalism.MainNotions.G.ExtremalProjector

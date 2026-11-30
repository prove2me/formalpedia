-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_unit_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:13:44.230821+00:00
-- url     : https://prove2.me/submissions/ef0f7bfb-701f-4ae4-9b06-e5d76a9a82a8

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
import Theorems.hex_32.hex_37.Thm_Formalism_MainNotions_N_Ln34_gradNPf_v_nonneg
import Theorems.hex_62.hex_e7.Thm_Formalism_MainNotions_N_Ln34_gradNPf_isUnit_of_v
import Theorems.hex_79.hex_95.Thm_Formalism_MainNotions_N_Ln34_gradNPf_zero_lt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.N.Ln34
open Finset
section GradNPfVal
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
private theorem val_add_eq_left_of_val_lt (x y : L) (h : v x < v y) : v (x + y) = v x := by
  have h1 : min (v x) (v y) ≤ v (x + y) := v.map_add x y
  rw [min_eq_left h.le] at h1
  refine le_antisymm ?_ h1
  by_contra hc
  push_neg at hc
  have h2 : min (v (x + y)) (v (-y)) ≤ v (x + y + -y) := v.map_add _ _
  have e : x + y + -y = x := by ring
  rw [e, v.map_neg] at h2
  exact lt_irrefl _ (lt_of_lt_of_le (lt_min hc h) h2)
end GradNPfVal
end Formalism.MainNotions.N.Ln34
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
include hι hR
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (lO d : O) (hl : v (ι lO) = 1) : IsUnit (1 + lO * d) := by
  apply gradNPf_isUnit_of_v v ι hι hR
  have h0 : 0 ≤ v (ι d) := gradNPf_v_nonneg v ι hR d
  have hy : v (ι lO * ι d) = 1 + v (ι d) := by rw [v.map_mul, hl]
  have hle : (1 : WithTop ℚ) ≤ 1 + v (ι d) := by
    first
      | exact le_add_of_nonneg_right h0
      | simpa using add_le_add_left h0 1
  have hlt : v (1 : L) < v (ι lO * ι d) := by
    rw [v.map_one, hy]
    exact lt_of_lt_of_le gradNPf_zero_lt_one hle
  rw [_root_.map_add, _root_.map_one, _root_.map_mul, val_add_eq_left_of_val_lt v _ _ hlt, v.map_one]
end Formalism.MainNotions.N.Ln34

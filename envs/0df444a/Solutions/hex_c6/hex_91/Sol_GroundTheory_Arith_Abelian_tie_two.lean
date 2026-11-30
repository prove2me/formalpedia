-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.tie_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:24.580645+00:00
-- url     : https://prove2.me/submissions/03a04701-4e72-4c3b-a5b4-19a228c98420

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_bb.hex_c7.Thm_GroundTheory_Arith_Abelian_v_ne_top
import Theorems.hex_e0.hex_cc.Thm_GroundTheory_Arith_Abelian_one_le_v_iff
import Theorems.hex_a8.hex_3f.Thm_GroundTheory_Arith_Abelian_v_cube_add
import Theorems.hex_9f.hex_5a.Thm_GroundTheory_Arith_Abelian_v_sum_eq
import Theorems.hex_bf.hex_ad.Thm_GroundTheory_Arith_Abelian_v_x_of
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {π : 𝒪}
  (hπ : Irreducible π)
local notation "v" => addVal 𝒪
variable {e q : 𝒪}
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {x y : 𝒪} (he : IsUnit e) (hq : q ≠ 0) (h : y * (y + e * x) = x ^ 3 + q)
    (dy : π ∣ y) (ht : v y = v (y + e * x)) : 2 * v y = v q := by
  have hs := v_sum_eq h
  obtain ⟨hmin, -⟩ := v_x_of (x := x) (y := y) he
  rw [← ht, min_self] at hmin
  rw [← ht] at hs
  have hy1 : 1 ≤ v y := (one_le_v_iff hπ).2 dy
  have hqt := v_ne_top hq
  obtain ⟨c1, c2, c3⟩ := v_cube_add x q
  rcases lt_trichotomy (3 * v x) (v q) with h3 | h3 | h3
  · exfalso
    rw [c1 h3] at hs
    have hxt : v x ≠ ⊤ := by
      rintro hx; rw [hx] at h3; simp at h3
    have hyt : v y ≠ ⊤ := ne_top_of_le_ne_top hxt hmin
    lift v x to ℕ using hxt with m hm
    lift v y to ℕ using hyt with a ha
    have e1 : a + a = 3 * m := by exact_mod_cast hs
    have e2 : a ≤ m := by exact_mod_cast hmin
    have e3 : 1 ≤ a := by exact_mod_cast hy1
    omega
  · exfalso
    have hs' := c3 h3
    rw [← hs, ← h3] at hs'
    have hxt : v x ≠ ⊤ := by
      rintro hx; rw [hx] at h3; exact hqt (by rw [← h3]; simp)
    have hyt : v y ≠ ⊤ := ne_top_of_le_ne_top hxt hmin
    lift v x to ℕ using hxt with m hm
    lift v y to ℕ using hyt with a ha
    have e1 : 3 * m ≤ a + a := by exact_mod_cast hs'
    have e2 : a ≤ m := by exact_mod_cast hmin
    have e3 : 1 ≤ a := by exact_mod_cast hy1
    omega
  · rw [c2 h3] at hs
    rw [two_mul, hs]
end GroundTheory.Arith.Abelian

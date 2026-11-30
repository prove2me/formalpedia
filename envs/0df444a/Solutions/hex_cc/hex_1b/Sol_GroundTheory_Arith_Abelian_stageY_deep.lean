-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.stageY_deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:29.773948+00:00
-- url     : https://prove2.me/submissions/c9a7e971-6bad-4704-9ac3-4eb0b041c4ba

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Theorems.hex_0e.hex_8d.Thm_GroundTheory_Arith_Abelian_deep_step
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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {j : ℕ} (hj : 2 ≤ j) (hS : StageY π j W) {x y : 𝒪}
    (e : W.toAffine.Equation x y) (hx : π ^ 2 ∣ x) (hy : π ∣ y) : π ^ j ∣ x ∧ π ^ j ∣ y := by
  have key : ∀ m, 1 ≤ m → m ≤ j → π ^ m ∣ x ∧ π ^ m ∣ y := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => exact fun _ => ⟨by simpa using (dvd_pow_self π two_ne_zero).trans hx, by simpa using hy⟩
    | succ m hm ih =>
      intro hmj
      obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := ih (by omega)
      have hX3 : π ^ 2 ∣ π ^ m * X ^ 3 := by
        rcases Nat.lt_or_ge m 2 with hm2 | hm2
        · obtain rfl : m = 1 := by omega
          have hX : π ∣ X := by
            obtain ⟨c, hc⟩ := hx
            exact ⟨c, mul_left_cancel₀ hπ.ne_zero (by linear_combination hc)⟩
          obtain ⟨X', rfl⟩ := hX
          exact ⟨X' ^ 3 * π ^ 2, by ring⟩
        · exact dvd_mul_of_dvd_left (pow_dvd_pow π hm2) _
      obtain ⟨⟨X', rfl⟩, ⟨Y', rfl⟩⟩ := deep_step W hπ hmj hS e hX3
      exact ⟨⟨X', by ring⟩, ⟨Y', by ring⟩⟩
  exact key j (by omega) le_rfl
end GroundTheory.Arith.Abelian

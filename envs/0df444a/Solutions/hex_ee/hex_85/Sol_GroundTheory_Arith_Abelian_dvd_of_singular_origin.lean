-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.dvd_of_singular_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:51:13.601468+00:00
-- url     : https://prove2.me/submissions/bdde54ff-8879-4097-91ff-cfe103c6c15f

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_71.hex_ff.Thm_GroundTheory_Arith_Abelian_dvd_iff_residue_eq_zero
import Theorems.hex_fb.hex_c6.Thm_GroundTheory_Arith_Abelian_dvd_partials_of_singular
import Theorems.hex_57.hex_c1.Thm_GroundTheory_Arith_Abelian_equation_residue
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
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
omit [IsFractionRing 𝒪 K]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) (h6 : π ∣ W.a₆) {x y : 𝒪}
    (h : W.toAffine.Equation x y) (hs : ¬(curveRed W).Nonsingular (residue 𝒪 x) (residue 𝒪 y)) :
    π ∣ x ∧ π ∣ y := by
  obtain ⟨hA, hB⟩ := dvd_partials_of_singular W hπ h hs
  rw [dvd_iff_residue_eq_zero hπ] at h3 h4 h6 hA hB ⊢
  rw [dvd_iff_residue_eq_zero hπ]
  have he := equation_residue W h
  rw [WeierstrassCurve.Affine.equation_iff] at he
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆] at hA hB he
  set X := residue 𝒪 x
  set Y := residue 𝒪 y
  have hX3 : X ^ 3 = 0 := by
    linear_combination (-X) * hA + (-Y) * hB + 2 * he + X * h4 - Y * h3 + 2 * h6
  have hX : X = 0 := pow_eq_zero_iff (by norm_num) |>.1 hX3
  refine ⟨hX, ?_⟩
  have hY2 : Y ^ 2 = 0 := by
    rw [hX] at he
    linear_combination he - Y * h3 + h6
  exact pow_eq_zero_iff (by norm_num) |>.1 hY2
end GroundTheory.Arith.Abelian

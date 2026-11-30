-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.dvd_partials_of_singular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:36:31.441425+00:00
-- url     : https://prove2.me/submissions/aa37e1d7-1bfc-4ef2-984d-8ac5746457f8

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_71.hex_ff.Thm_GroundTheory_Arith_Abelian_dvd_iff_residue_eq_zero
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
theorem _root_.solution {x y : 𝒪} (h : W.toAffine.Equation x y)
    (hs : ¬(curveRed W).Nonsingular (residue 𝒪 x) (residue 𝒪 y)) :
    π ∣ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ∧ π ∣ 2 * y + W.a₁ * x + W.a₃ := by
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hs
  push Not at hs
  obtain ⟨hA, hB⟩ := hs (equation_residue W h)
  rw [dvd_iff_residue_eq_zero hπ, dvd_iff_residue_eq_zero hπ]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄] at hA hB ⊢
  exact ⟨hA, hB⟩
end GroundTheory.Arith.Abelian

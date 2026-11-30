-- Prove2me | Theorems.hex_27.hex_13.Thm_GroundTheory_Arith_Abelian_exists_integral_coords_of_sum_zero
-- name    : GroundTheory.Arith.Abelian.exists_integral_coords_of_sum_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:47:47.369793+00:00
-- url     : https://prove2.me/theorems/271361f5-10bb-543c-a428-9036aff47849
-- title:
--   Abelian: exists integral coords of sum zero
-- statement:
--   The Abelian construction uses the exists integral coords of sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L193-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L193-L224

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K

theorem GroundTheory.Arith.Abelian.exists_integral_coords_of_sum_zero (h1 : π ∣ W.a₁) {A₂ : 𝒪} (h2 : W.a₂ = π * A₂) (h3 : π ^ 2 ∣ W.a₃)
    (h4 : π ^ 3 ∣ W.a₄) (h6 : π ^ 4 ∣ W.a₆) {P₁ P₂ P₃ : (curveK K W).Point}
    (hP₁ : P₁ ∉ E0Set K W) (hP₂ : P₂ ∉ E0Set K W) (hP₃ : P₃ ∉ E0Set K W)
    (hs : P₁ + P₂ + P₃ = 0) :
    ∃ X₁ y₁ X₂ y₂ X₃ y₃ : 𝒪, (∃ h, P₁ = Point.some (ι (π * X₁)) (ι y₁) h) ∧
      (∃ h, P₂ = Point.some (ι (π * X₂)) (ι y₂) h) ∧ (∃ h, P₃ = Point.some (ι (π * X₃)) (ι y₃) h) ∧
      π ∣ X₁ + X₂ + X₃ + A₂ ∧ π ∣ X₁ * X₂ + X₁ * X₃ + X₂ * X₃ ∧ π ∣ X₁ * X₂ * X₃ := by sorry

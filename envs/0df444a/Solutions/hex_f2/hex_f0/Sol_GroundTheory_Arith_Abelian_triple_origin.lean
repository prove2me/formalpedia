-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.triple_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:06:27.777205+00:00
-- url     : https://prove2.me/submissions/56a7bd55-bee0-4dab-b072-d7a6f85dd66b

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_08.hex_b7.Thm_GroundTheory_Arith_Abelian_exists_integral_line
import Theorems.hex_f6.hex_bc.Thm_GroundTheory_Arith_Abelian_exists_of_notMem_E0Set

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
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [DecidableEq K] (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) (h6 : π ∣ W.a₆)
    {P₁ P₂ P₃ : (curveK K W).Point} (hP₁ : P₁ ∉ E0Set K W) (hP₂ : P₂ ∉ E0Set K W)
    (hP₃ : P₃ ∉ E0Set K W) (hs : P₁ + P₂ + P₃ = 0) :
    ∃ x₁ y₁ x₂ y₂ x₃ y₃ ℓ ν : 𝒪,
      (∃ h, P₁ = Point.some (ι x₁) (ι y₁) h) ∧ (∃ h, P₂ = Point.some (ι x₂) (ι y₂) h) ∧
      (∃ h, P₃ = Point.some (ι x₃) (ι y₃) h) ∧
      W.toAffine.Equation x₁ y₁ ∧ W.toAffine.Equation x₂ y₂ ∧ W.toAffine.Equation x₃ y₃ ∧
      π ∣ x₁ ∧ π ∣ y₁ ∧ π ∣ x₂ ∧ π ∣ y₂ ∧ π ∣ x₃ ∧ π ∣ y₃ ∧
      y₁ = ℓ * x₁ + ν ∧ y₂ = ℓ * x₂ + ν ∧ y₃ = ℓ * x₃ + ν ∧
      x₁ + x₂ + x₃ = ℓ ^ 2 + W.a₁ * ℓ - W.a₂ ∧
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = W.a₄ - 2 * ℓ * ν - W.a₁ * ν - W.a₃ * ℓ ∧
      x₁ * x₂ * x₃ = ν ^ 2 + W.a₃ * ν - W.a₆ := by
  obtain ⟨x₁, y₁, h₁, rfl, e₁, dx₁, dy₁⟩ := exists_of_notMem_E0Set K W hπ h3 h4 h6 hP₁
  obtain ⟨x₂, y₂, h₂, rfl, e₂, dx₂, dy₂⟩ := exists_of_notMem_E0Set K W hπ h3 h4 h6 hP₂
  obtain ⟨x₃, y₃, h₃, rfl, e₃, dx₃, dy₃⟩ := exists_of_notMem_E0Set K W hπ h3 h4 h6 hP₃
  obtain ⟨ℓ, ν, l1, l2, l3, v1, v2, v3⟩ := exists_integral_line K W h₁ h₂ h₃ hs
  exact ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, ⟨h₁, rfl⟩, ⟨h₂, rfl⟩, ⟨h₃, rfl⟩, e₁, e₂, e₃, dx₁, dy₁,
    dx₂, dy₂, dx₃, dy₃, l1, l2, l3, v1, v2, v3⟩
end GroundTheory.Arith.Abelian

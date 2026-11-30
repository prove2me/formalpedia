-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.variableChange_raises_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:45:55.137224+00:00
-- url     : https://prove2.me/submissions/fca667ec-38fb-47d6-8477-94fa086c89ad

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {A₁ A₂ A₃ A₄ A₆ : 𝒪} (h1 : W.a₁ = π * A₁) (h2 : W.a₂ = π * A₂)
    (h3 : W.a₃ = π ^ 2 * A₃) (h4 : W.a₄ = π ^ 2 * A₄) (h6 : W.a₆ = π ^ 3 * A₆) {X₁ : 𝒪}
    (hP : π ∣ X₁ ^ 3 + A₂ * X₁ ^ 2 + A₄ * X₁ + A₆) (hD : π ∣ 3 * X₁ ^ 2 + 2 * A₂ * X₁ + A₄) :
    let W' := (⟨1, π * X₁, 0, 0⟩ : VariableChange 𝒪) • W
    π ∣ W'.a₁ ∧ π ∣ W'.a₂ ∧ π ^ 2 ∣ W'.a₃ ∧ π ^ 3 ∣ W'.a₄ ∧ π ^ 4 ∣ W'.a₆ := by
  intro W'
  simp only [W', variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
  obtain ⟨Z, hZ⟩ := hD
  obtain ⟨Z', hZ'⟩ := hP
  rw [h1, h2, h3, h4, h6]
  refine ⟨⟨A₁, by ring⟩, ⟨A₂ + 3 * X₁, by ring⟩, ⟨A₃ + X₁ * A₁, by ring⟩, ⟨Z, ?_⟩, ⟨Z', ?_⟩⟩
  · linear_combination π ^ 2 * hZ
  · linear_combination π ^ 3 * hZ'
end GroundTheory.Arith.Abelian

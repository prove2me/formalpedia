-- Prove2me | solution 1 for P2M_GroundTheory_Arith_Abelian_stageY_dvd___056233582ea8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:07:05.453831+00:00
-- url     : https://prove2.me/submissions/48873eeb-05cf-466b-99f6-970af570556a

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
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {i : ℕ} (hS : StageY π (i + 2) W) : π ^ (2 * i + 7) ∣ W.Δ := by
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂, -⟩, ⟨B₃, hB₃⟩, ⟨B₄, hB₄⟩, ⟨B₆, hB₆⟩⟩ := hS
  set c₂ := π * A₁ ^ 2 + 4 * A₂
  set c₄ := 2 * B₄ + A₁ * B₃
  set c₆ := B₃ ^ 2 + 4 * B₆
  set c₈ := π * A₁ ^ 2 * B₆ + 4 * A₂ * B₆ - π * A₁ * B₃ * B₄ + A₂ * B₃ ^ 2 - π * B₄ ^ 2
  have e2 : W.b₂ = π * c₂ := by
    rw [WeierstrassCurve.b₂, hA₁, hA₂]; ring
  have e4 : W.b₄ = π ^ (i + 3) * c₄ := by
    rw [WeierstrassCurve.b₄, hA₁, hB₃, hB₄]; ring
  have e6 : W.b₆ = π ^ (2 * i + 4) * c₆ := by
    rw [WeierstrassCurve.b₆, hB₃, hB₆]; ring
  have e8 : W.b₈ = π ^ (2 * i + 5) * c₈ := by
    rw [WeierstrassCurve.b₈, hA₁, hA₂, hB₃, hB₄, hB₆]; ring
  rw [WeierstrassCurve.Δ, e2, e4, e6, e8]
  exact ⟨-c₂ ^ 2 * c₈ - 8 * π ^ (i + 2) * c₄ ^ 3 - 27 * π ^ (2 * i + 1) * c₆ ^ 2 +
    9 * π ^ (i + 1) * c₂ * c₄ * c₆, by ring⟩
end GroundTheory.Arith.Abelian

-- Prove2me | Theorems.hex_2d.hex_63.Thm_GlobalTheory_PolFan_starDepth_on_cell
-- name    : GlobalTheory.PolFan.starDepth_on_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:43:38.753192+00:00
-- url     : https://prove2.me/theorems/2d6347e7-e6fb-546d-9b9a-11e03d6c1e0d
-- title:
--   Pol Fan: star Depth on cell
-- statement:
--   The Pol Fan construction uses the star Depth on cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthLeOnCentreCell.lean#L139-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthLeOnCentreCell.lean#L139-L213

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_d3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraints
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthLeOnCentreCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory.PolFan.StarOnCell

theorem GlobalTheory.PolFan.starDepth_on_cell : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ)
    (ψ w : InvFun (𝓞 E)), IsPolyFan H.bar q ψ → IsCentreSet H.bar q ψ w → ∀ (X : Type) [AddCommGroup X]
    [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q →
    ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCell H.bar ψ γ → ∀ β₀ ∈ balForms H.bar X,
    (∀ y, 0 ≤ β₀ y y) → w.evalZ β₀ = 1 → InRCone γ β₀ → ∀ (m' : ℕ) (s : Fin m' ↪ Fin m)
    (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), IsFaceCut γ s h → 0 < h β₀ →
    (∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → InRCone γ β →
      (h β₀ : ℝ) * (starDepth H.bar ψ w).evalZ β ≤ h β) ∧
    (starDepth H.bar ψ w).evalZ β₀ = 1 ∧ (∀ j, (starDepth H.bar ψ w).evalZ (γ (s j)) = 0) ∧
    ∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → InRCone γ β →
      (h β₀ : ℝ) * (starDepth H.bar ψ w).evalZ β = h β →
      ∃ (k : ℕ) (c : Fin (m' + 1) → ℕ), 0 < k ∧
        k • β = ∑ i, c i • (Fin.cons β₀ fun j => γ (s j) : Fin (m' + 1) → LinearMap.BilinForm ℤ X) i := by sorry

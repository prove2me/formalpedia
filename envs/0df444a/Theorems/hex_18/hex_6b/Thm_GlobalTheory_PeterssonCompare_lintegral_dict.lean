-- Prove2me | Theorems.hex_18.hex_6b.Thm_GlobalTheory_PeterssonCompare_lintegral_dict
-- name    : GlobalTheory.PeterssonCompare.lintegral_dict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:53:21.866376+00:00
-- url     : https://prove2.me/theorems/186bca1e-1332-5ae8-bec4-a34fde98029a
-- title:
--   Petersson Compare: lintegral dict
-- statement:
--   The Petersson Compare construction uses the lintegral dict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DetNeZeroOfOrth.lean#L97-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DetNeZeroOfOrth.lean#L97-L248

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_8a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LintegralUnfoldArithmeticQuotientDoubleCosetsStatement
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigidStatement
import Definitions.hex_0b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDiscreteArithGroupImageRealUnitaryStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMeasurePreservingFrameChangeProportionalHeStatement
import Definitions.hex_56.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetNeZeroOfOrth
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeterssonCompare
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf (lact_mul lact_one lact_rmul lact_inv)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.PeterssonCompare.lintegral_dict {Comp : Type} [Fintype Comp] (X : Comp → Data E r) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (Γ Gi Kf H : Subgroup G) [Countable Γ] {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    (h0 : μ 𝓕 ≠ 0) (h1 : μ 𝓕 ≠ ⊤) (hH : MeasurableSet (H : Set G))
    (hmem : ∀ h, h ∈ H ↔ ∃ a ∈ Gi, ∃ z ∈ Kf, h = a * z)
    (dict : G → Σ k, Frame (X k).Ψ r) (ar : (E →+* ℂ) → G →* Matrix (Fin r) (Fin r) ℂ)
    (J : (E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ) (x0 : ∀ k, Frame (X k).Ψ r)
    (hΨ : ∀ k k', (X k).Ψ = (X k').Ψ ∧ (X k).p0 = (X k').p0)
    (hJ : ∀ τ, (J τ).IsHermitian ∧ (J τ).det ≠ 0)
    (hc : ∀ k (τ : (X k).Ψ), Continuous (ar τ.1))
    (hu : ∀ k (τ : (X k).Ψ) g, (ar τ.1 g)ᵀ * J τ.1 * (ar τ.1 g).map (starRingEnd ℂ) = J τ.1)
    (hs : ∀ k (u : (X k).Ψ → Matrix (Fin r) (Fin r) ℂ), (∀ τ, (u τ)ᵀ * J τ.1 * (u τ).map (starRingEnd ℂ) = J τ.1) →
      ∃ h ∈ Gi, ∀ τ : (X k).Ψ, ar τ.1 h = u τ)
    (hK : ∀ k (τ : (X k).Ψ), ∀ z ∈ Kf, ar τ.1 z = 1)
    (hΓ : ∀ k, ∀ γ ∈ Γ, (∀ τ : (X k).Ψ, ar τ.1 γ = 1) → γ = 1)
    (dL : ∀ γ ∈ Γ, ∀ g, SameOrb X (dict g) (dict (γ * g)))
    (dR : ∀ z ∈ Kf, ∀ g, SameOrb X (dict g) (dict (g * z)))
    (d0 : ∀ k, x0 k ∈ (X k).dom ∧ ∃ g, dict g = ⟨k, x0 k⟩)
    (dI : ∀ g, ∀ h ∈ Gi, ∃ γ ∈ (X (dict g).1).Γ, dict (g * h) = ⟨(dict g).1, lact γ (rmul (dict g).2 fun τ =>
      ((mat (x0 (dict g).1) τ)⁻¹ * ar τ.1 h * mat (x0 (dict g).1) τ : Matrix (Fin r) (Fin r) ℂ))⟩)
    (dD : ∀ g, (dict g).2 ∈ (X (dict g).1).dom)
    (dF : ∀ g g', SameOrb X (dict g) (dict g') → ∃ γ ∈ Γ, ∃ z ∈ Kf, g' = γ * g * z)
    (dU : ∀ g τ i, ‖dmin (X (dict g).1).Gm (dict g).2 τ i‖ = 1) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ ∀ F : ∀ k, Frame (X k).Ψ r → ℝ≥0∞, (∀ k, Measurable (F k)) →
      (∀ k, ∀ γ ∈ (X k).Γ, ∀ x ∈ (X k).dom, F k (lact γ x) = F k x) →
      (∀ k, ∀ b ∈ Bor (X k).Ψ r, ∀ x ∈ (X k).dom, F k (rmul x b) = F k x) →
      Measurable (fun g => F (dict g).1 (dict g).2) ∧
        ∫⁻ g in 𝓕, F (dict g).1 (dict g).2 ∂μ = κ * ∑ k, quotInt (X k) (F k) := by sorry

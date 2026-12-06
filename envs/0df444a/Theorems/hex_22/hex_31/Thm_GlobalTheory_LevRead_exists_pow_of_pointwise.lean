-- Prove2me | Theorems.hex_22.hex_31.Thm_GlobalTheory_LevRead_exists_pow_of_pointwise
-- name    : GlobalTheory.LevRead.exists_pow_of_pointwise
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:24:39.959478+00:00
-- url     : https://prove2.me/theorems/2231d2d5-9edf-5ba0-a83f-f4dd92ef8e18
-- title:
--   Lev Read: exists pow of pointwise
-- statement:
--   The Lev Read construction uses the exists pow of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverPullbackReadingEqUnitConstPowMul.lean#L132-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverPullbackReadingEqUnitConstPowMul.lean#L132-L195

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_b2.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExistsBorelOrthonormalMove
import Definitions.hex_79.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EqZeroOfMulEqZero
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevRead
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LevRead.exists_pow_of_pointwise (X₂ X : Data E r) (δ : GL (Fin r) E) (hΨ : ∀ τ : E →+* ℂ, τ ∈ X₂.Ψ ↔ τ ∈ X.Ψ) {ι : Type}
    (m : ι → ℕ) (la₂ : ι → Wt X₂.Ψ r) (la : ι → Wt X.Ψ r)
    (hla : ∀ i (τ : E →+* ℂ) (h₂ : τ ∈ X₂.Ψ) (h₁ : τ ∈ X.Ψ) (a : Fin r), la₂ i ⟨τ, h₂⟩ a = la i ⟨τ, h₁⟩ a)
    (Q₂ : ι → Frame X₂.Ψ r → ℂ) (Q : ι → Frame X.Ψ r → ℂ)
    (hQ₂ : ∀ i, X₂.IsSec (la₂ i) (Q₂ i)) (hQ : ∀ i, X.IsSec (la i) (Q i))
    (hdom : ∀ x ∈ X₂.dom, ∀ x', GlobalTheory.LevModel.Moved X₂ X δ x x' → x' ∈ X.dom)
    (hpt : ∀ x ∈ X₂.dom, ∀ x', GlobalTheory.LevModel.Moved X₂ X δ x x' →
      ∃ t : ℂ, ((∀ τ i, ‖dmin X₂.Gm x τ i‖ = 1) → ‖t‖ = 1) ∧ ∀ i, Q₂ i x = t ^ m i * Q i x') :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, ∀ x ∈ X₂.dom, ∀ x', GlobalTheory.LevModel.Moved X₂ X δ x x' → Q₂ i x = u ^ m i * Q i x' := by sorry

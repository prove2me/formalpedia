-- Prove2me | solution 1 for GlobalTheory.T.isFundamentalSet_chart_preimage_fundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:42:30.259392+00:00
-- url     : https://prove2.me/submissions/b067bc59-316e-403c-b812-4fd8411f6c12

import Mathlib
import Definitions.hex_58.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFundamentalSetChartPreimageFundamentalDomain
import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_95.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFundamentalSetChartPreimageFundamentalDomainStatement
import Theorems.hex_39.hex_e9.Thm_GlobalTheory_FlagFibre_FundPre_isFundSet_preimage


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r j : ℕ) (X : Data E r) (hj : j ≤ r) (Tau : Type) [Fintype Tau] (κ : Tau ≃ X.Ψ), X.p0 = r - j → (∀ γ ∈ X.Γ, ∀ x ∈ X.dom, domPt X hj κ (lact γ x) = domPt X hj κ x → γ = 1) → (∀ N, MeasurableSet N → N ⊆ DomFlat Tau j (r - j) → muD Tau j (r - j) N = 0 → muF X (x0F X) (proj X hj κ ⁻¹' N) = 0) → ∀ F, IsFD (gammaU X hj κ) F → ∃ F', MeasurableSet F' ∧ F' ⊆ F ∧ muD Tau j (r - j) (F \ F') = 0 ∧ IsFundSet X (x0F X) (proj X hj κ ⁻¹' F' ∩ OmF X (x0F X)) := by
  first | exact @GlobalTheory.FlagFibre.FundPre.isFundSet_preimage | exact GlobalTheory.FlagFibre.FundPre.isFundSet_preimage | (intros; apply GlobalTheory.FlagFibre.FundPre.isFundSet_preimage <;> assumption)
end _root_.GlobalTheory.T

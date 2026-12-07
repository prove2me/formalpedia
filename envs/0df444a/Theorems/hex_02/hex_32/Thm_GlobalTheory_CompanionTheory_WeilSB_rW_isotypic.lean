-- Prove2me | Theorems.hex_02.hex_32.Thm_GlobalTheory_CompanionTheory_WeilSB_rW_isotypic
-- name    : GlobalTheory.CompanionTheory.WeilSB.rW_isotypic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:24.860761+00:00
-- url     : https://prove2.me/theorems/0232373c-5fcc-5e73-a3b5-a3255171354d
-- title:
--   Weil SB: r W isotypic
-- statement:
--   The Weil SB construction uses the r W isotypic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnstatedLocalWeilLemma.lean#L146-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnstatedLocalWeilLemma.lean#L146-L179

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSB
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.WeilSB.rW_isotypic (χ : AddChar F Circle) (μ : Measure E) [μ.IsAddHaarMeasure] (lam : ℂ)
    (a b c d : F) {Φ : E → ℂ} {u : E} (hu : Algebra.norm F u = 1) {k : ℂ}
    (hΦ : ∀ x, Φ (x * u) = k * Φ x) (x : E) :
    rW χ (conj F E) μ lam a b c d Φ (x * u) = k * rW χ (conj F E) μ lam a b c d Φ x := by sorry

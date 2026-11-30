-- Prove2me | Theorems.hex_15.hex_7e.Thm_GlobalTheory_CompanionTheory_SW_Hensel_pi_eq_mul
-- name    : GlobalTheory.CompanionTheory.SW.Hensel.pi_eq_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:11:55.144274+00:00
-- url     : https://prove2.me/theorems/157eb4bc-0105-54cc-9a7f-d31a1cd90a5e
-- title:
--   Hensel: pi eq mul
-- statement:
--   The Hensel construction uses the pi eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/PrimitiveVectorQuadraticLevelMeasure.lean#L210-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/PrimitiveVectorQuadraticLevelMeasure.lean#L210-L246

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_2e.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalHaarQuadraticSubstitutionInvariantStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_17.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PrimitiveVectorQuadraticLevelMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Hensel
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {lam : Measure (Fv F v)}

theorem GlobalTheory.CompanionTheory.SW.Hensel.pi_eq_mul [SigmaFinite lam] (i : ι) {S E : Set (ι → Fv F v)} (hS : MeasurableSet S)
    (hE : MeasurableSet E) (C : ℝ≥0∞) (hC : C ≠ ⊤) (x₀ : ι → Fv F v)
    (h1 : ∀ x, x ∈ E → lam {t | Function.update x i t ∈ S} = C)
    (h0 : ∀ x, x ∉ E → lam {t | Function.update x i t ∈ S} = 0) :
    (Measure.pi fun _ : ι => lam) S =
      C * (∫⋯∫⁻_(Finset.univ.erase i), E.indicator 1 ∂(fun _ : ι => lam)) x₀ := by sorry

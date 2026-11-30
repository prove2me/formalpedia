-- Prove2me | Theorems.hex_21.hex_4b.Thm_GlobalTheory_CompanionTheory_SW_Hensel_slice_form
-- name    : GlobalTheory.CompanionTheory.SW.Hensel.slice_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:12:15.845101+00:00
-- url     : https://prove2.me/theorems/214b0c3c-ce20-51c0-b30a-bdefa65d6e48
-- title:
--   Hensel: slice form
-- statement:
--   The Hensel construction uses the slice form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/PrimitiveVectorQuadraticLevelMeasure.lean#L142-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/PrimitiveVectorQuadraticLevelMeasure.lean#L142-L208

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

theorem GlobalTheory.CompanionTheory.SW.Hensel.slice_form (hstd : IsStdV v lam) (h2 : Valued.v (2 : Fv F v) = 1)
    {B : Matrix ι ι (Fv F v)} (hs : B.IsSymm) (hB : ∀ i j, Valued.v (B i j) ≤ 1)
    {x₀ : ι → Fv F v} (hx₀ : ∀ i, Valued.v (x₀ i) ≤ 1) {i : ι}
    (hi : Valued.v ((B *ᵥ x₀) i) = 1) {A : Set (Fv F v)} (hA : MeasurableSet A)
    {x : ι → Fv F v} (hx : ∀ j, j ≠ i → Valued.v (x j - x₀ j) < 1) :
    lam {t | Function.update x i t ∈ {y : ι → Fv F v | (∀ j, Valued.v (y j - x₀ j) < 1) ∧
        (2 : Fv F v)⁻¹ * (y ⬝ᵥ (B *ᵥ y)) ∈ A}} =
      lam (A ∩ {s | Valued.v (s - (2 : Fv F v)⁻¹ * (x₀ ⬝ᵥ (B *ᵥ x₀))) < 1}) := by sorry

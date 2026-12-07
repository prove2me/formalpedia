-- Prove2me | Theorems.hex_33.hex_09.Thm_GlobalTheory_CompanionTheory_WeilPush_haar_identity
-- name    : GlobalTheory.CompanionTheory.WeilPush.haar_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:59.834508+00:00
-- url     : https://prove2.me/theorems/3309c039-f45e-5d01-aac8-d29a7acb06e1
-- title:
--   Weil Push: haar identity
-- statement:
--   The Weil Push construction uses the haar identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormGaussIntegralSign.lean#L92-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormGaussIntegralSign.lean#L92-L116

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_a6.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormGaussIntegralSign
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPush
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.WeilPush.haar_identity (h : Continuous (algebraMap F E)) (a : Fˣ) (κ₀ : NNReal)
    (H : (multHaar E).map (normUnits F E) + (multHaar E).map (fun x => a * normUnits F E x) =
      κ₀ • multHaar F) {S : Set F} (hS : MeasurableSet S) :
    multHaarConst E * (haarIntegers E ((Algebra.norm F : E → F) ⁻¹' S) +
      (modulus (a : F) : ENNReal) * haarIntegers E ((fun u : E => (a : F) * Algebra.norm F u) ⁻¹' S)) =
    (κ₀ : ENNReal) * multHaarConst F * haarIntegers F S := by sorry

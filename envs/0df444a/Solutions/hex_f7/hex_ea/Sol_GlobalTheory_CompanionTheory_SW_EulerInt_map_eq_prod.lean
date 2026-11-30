-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.EulerInt.map_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:21:26.604248+00:00
-- url     : https://prove2.me/submissions/f9c69306-eee2-461e-a920-af304817319e

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_f1.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductLocallyFinite
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerInt
namespace GlobalTheory.CompanionTheory.SW.EulerInt
theorem _root_.solution {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
    {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    (I : Measure X) (μ₀ : Measure Y) (μ : ∀ i, Measure (Z i)) [SigmaFinite μ₀]
    [∀ i, SigmaFinite (μ i)] (c : ℝ≥0) (P : X → Y × ∀ i, Z i) (hP : Measurable P)
    (h : ∀ (A : Set Y) (B : ∀ i, Set (Z i)), MeasurableSet A → (∀ i, MeasurableSet (B i)) →
      I (P ⁻¹' (A ×ˢ Set.univ.pi B)) = (c : ℝ≥0∞) * (μ₀ A * ∏ i, μ i (B i))) :
    I.map P = (c • μ₀).prod (Measure.pi μ) := by
  symm
  refine Measure.prod_eq_generateFrom (C := {s | MeasurableSet s})
    (D := Set.univ.pi '' Set.univ.pi fun i => {s | MeasurableSet s})
    MeasurableSpace.generateFrom_measurableSet generateFrom_pi
    MeasurableSpace.isPiSystem_measurableSet isPiSystem_pi
    ((c • μ₀).toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn) ?_
  rintro s hs _ ⟨B, hB, rfl⟩
  have hB' : ∀ i, MeasurableSet (B i) := fun i => hB i (Set.mem_univ i)
  rw [Measure.map_apply hP (hs.prod (MeasurableSet.univ_pi hB')), h s B hs hB', Measure.pi_pi]
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc]
end GlobalTheory.CompanionTheory.SW.EulerInt

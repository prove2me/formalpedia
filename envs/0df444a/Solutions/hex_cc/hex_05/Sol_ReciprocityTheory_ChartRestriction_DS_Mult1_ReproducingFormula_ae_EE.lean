-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.ae_EE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:05:39.700743+00:00
-- url     : https://prove2.me/submissions/1c53da8b-0775-4c71-b250-c49c6eef6636

import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution (D : RealPlaceData k r Wp Wp) :
    ∀ᵐ q ∂(D.μG.prod (D.μW.prod D.μN)), q ∈ EE k r D.z := by
  have hG : ∀ᵐ y ∂D.μG, Matrix.of y ∈ GV k r := ae_iff.2 (measure_mono_null (fun y hy => hy) D.haarG.conc)
  have hW : ∀ᵐ y ∂D.μW, Matrix.of y ∈ UWset k r D.z :=
    ae_iff.2 (measure_mono_null (fun y hy => hy) D.haarW.conc)
  have hN : ∀ᵐ y ∂D.μN, Matrix.of y ∈ Nset k r := ae_iff.2 (measure_mono_null (fun y hy => hy) D.haarN.conc)
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := D.μG) (ν := D.μW.prod D.μN)).ae hG
  have hW' := (Measure.quasiMeasurePreserving_fst (μ := D.μW) (ν := D.μN)).ae hW
  have hN' := (Measure.quasiMeasurePreserving_snd (μ := D.μW) (ν := D.μN)).ae hN
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := D.μG) (ν := D.μW.prod D.μN)).ae (hW'.and hN')
  filter_upwards [h1, h2] with q hq1 hq2
  exact ⟨hq1, hq2.1, hq2.2⟩
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula

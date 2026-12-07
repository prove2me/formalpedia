-- Prove2me | solution 1 for UpperTheory.Dv.LagrForm.integral_pureA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:16:03.35539+00:00
-- url     : https://prove2.me/submissions/f5724006-454c-4f58-88e0-aaefe3ac107f

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_5d.hex_9f.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LagrForm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_37.hex_16.Thm_GroundTheory_Automorphic_GJMatrix_measurePreserving_splitEquivPi
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Matrix Classical
namespace UpperTheory.Dv.LagrForm
variable {F : Type} [Field F] [NumberField F] {κ ι : Type} [Fintype κ] [Fintype ι]
private theorem haar_property_of_scalar_multiples (P : ∀ {m : MeasurableSpace (ι → AF F)}, @Measure (ι → AF F) m → Prop)
    (hP : ∀ c : NNReal, P (c • adeleMeasurePi F (ι := ι)))
    (μ : @Measure (ι → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ) : P μ := by
  let _ : MeasurableSpace (AdeleRing (𝓞 F) F) := measurableSpace_adeleRing F
  have : BorelSpace (AdeleRing (𝓞 F) F) := borelSpace_adeleRing F
  have hb : BorelSpace (ι → AdeleRing (𝓞 F) F) := Pi.borelSpace
  have key : ∀ (m : MeasurableSpace (ι → AF F)) (_ : m = MeasurableSpace.pi) (μ : @Measure (ι → AF F) m),
      @Measure.IsAddHaarMeasure _ _ _ m μ → P μ := by
    rintro m rfl μ hμ
    rw [Measure.isAddLeftInvariant_eq_smul μ (adeleMeasurePi F)]
    exact hP _
  exact key _ hb.measurable_eq.symm μ hμ
end UpperTheory.Dv.LagrForm
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Matrix Classical
open UpperTheory UpperTheory.Dv UpperTheory.Dv.LagrForm
variable {F : Type} [Field F] [NumberField F] {κ ι : Type} [Fintype κ] [Fintype ι]
namespace UpperTheory.Dv.LagrForm
theorem _root_.solution (g : (ι → FiniteAdeleRing (𝓞 F) F) → ℂ)
    (μ : @Measure (ι → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ) :
    ∃ T : SInf F ι →L[ℂ] ℂ, ∀ f : SInf F ι, ∫ x, pureA F f g x ∂μ = T f := by
  refine haar_property_of_scalar_multiples (fun μ => ∃ T : SInf F ι →L[ℂ] ℂ, ∀ f : SInf F ι, ∫ x, pureA F f g x ∂μ = T f) (fun c => ?_) μ hμ
  have hb : BorelSpace (ι → mixedEmbedding.mixedSpace F) := Pi.borelSpace
  refine ⟨((c : ℂ) * ∫ y, g y ∂(finiteMeasurePi F)) •
    SchwartzMap.integralCLM ℂ (mixedMeasurePi F (ι := ι)), fun f => ?_⟩
  have h := (measurePreserving_splitEquivPi (K := F) (ι := ι)).integral_comp' (fun p => f p.1 * g p.2)
  rw [integral_prod_mul] at h
  rw [integral_smul_nnreal_measure, ContinuousLinearMap.smul_apply, SchwartzMap.integralCLM_apply]
  have h' : ∫ x, pureA F f g x ∂(adeleMeasurePi F) = _ := h
  rw [h', NNReal.smul_def, Complex.real_smul, smul_eq_mul]
  ring
end UpperTheory.Dv.LagrForm

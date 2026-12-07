-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermSd.mp_toVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:32.802812+00:00
-- url     : https://prove2.me/submissions/0dccec04-75bb-444a-9f09-90da876e3abd

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_55.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeightStatement
import Definitions.hex_9d.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquivStatement
import Definitions.hex_3c.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualHermMeasures
import Theorems.hex_32.hex_91.Thm_GlobalTheory_CompanionTheory_SW_HermSd_curry_mp
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_CompanionTheory_SW_HermSd_mp_comap
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_86.hex_2a.Thm_GlobalTheory_CompanionTheory_SW_TopK_topTens_props
import Theorems.hex_44.hex_ff.Thm_GlobalTheory_CompanionTheory_SW_coord_measures_haar
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ)
variable (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
variable [MeasurableSpace R] [BorelSpace R]
include hcm
namespace GlobalTheory.CompanionTheory.SW.HermSd
theorem _root_.solution {d : ℕ} (b : Module.Basis (Fin d) F E) (n : ℕ) (lam : Measure R)
    [lam.IsAddHaarMeasure] :
    MeasurePreserving (toVec R b n)
      ((Measure.pi fun _ : Fin n => lam).prod
        (Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => coordK R b lam))
      (Measure.pi fun _ : Idx n d => lam) := by
  obtain ⟨t1, t2, t3, t4, -, -, t7, -, -, -⟩ := GlobalTheory.CompanionTheory.SW.TopK.topTens_props F E σ hcm R
  haveI : BorelSpace (R ⊗[F] E) := ⟨rfl⟩
  let cK : R ⊗[F] E ≃ₜ (Fin d → R) := (t7 d b).homeomorph _
  have hH := (GlobalTheory.CompanionTheory.SW.coord_measures_haar F E σ hcm R d b lam inferInstance).1
  haveI : SigmaFinite (coordK R b lam) := inferInstance
  have hcK : MeasurePreserving cK (coordK R b lam) (Measure.pi fun _ => lam) :=
    mp_comap cK.toMeasurableEquiv _
  have mp1 := (MeasurePreserving.id (Measure.pi fun _ : Fin n => lam)).prod
    (measurePreserving_pi (fun _ : {p : Fin n × Fin n // p.1 < p.2} => coordK R b lam)
      (fun _ => Measure.pi fun _ => lam) fun _ => hcK)
  have mp2 := (MeasurePreserving.id (Measure.pi fun _ : Fin n => lam)).prod
    (curry_mp {p : Fin n × Fin n // p.1 < p.2} (Fin d) R lam).symm
  have mp3 := (measurePreserving_sumPiEquivProdPi (fun _ : Idx n d => lam)).symm
  have h := mp3.comp (mp2.comp mp1)
  convert h using 1
  funext x i
  cases i with
  | inl i => rfl
  | inr q => rfl
end GlobalTheory.CompanionTheory.SW.HermSd

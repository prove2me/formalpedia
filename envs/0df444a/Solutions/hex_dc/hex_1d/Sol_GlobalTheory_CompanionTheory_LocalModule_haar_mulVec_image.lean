-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalModule.haar_mulVec_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T00:00:59.609408+00:00
-- url     : https://prove2.me/submissions/4e3640d3-f6d1-4d35-aa4f-4268c4ab9bd1

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_10.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarImageGLScaling
import Theorems.hex_4c.hex_75.Thm_GlobalTheory_CompanionTheory_LocalModule_absF_eq_nnnorm
import Theorems.hex_09.hex_41.Thm_GlobalTheory_CompanionTheory_LocalModule_det_mulVecA
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_d8.hex_6c.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_adicCompletion_1544740343f9
import Theorems.hex_9b.hex_a1.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_secondCountableTopology_adicCompletion_14f2e2fe0504
import Theorems.hex_a3.hex_ab.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_absF_det_16728f0a45c5
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalModule
open IsDedekindDomain NumberField
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
local notation "Rv" => HeckeCharacterZeroLocus.SiegelWeilU.Fv F v
local notation "Av" => (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)
namespace GlobalTheory.CompanionTheory.LocalModule
theorem _root_.solution (lam : Measure (Fin n → Av)) [lam.IsAddHaarMeasure] (g : GL (Fin n) Av)
    (S : Set (Fin n → Av)) :
    lam ((fun x => g.1.mulVec x) '' S) =
      (absEv F E v (Matrix.GeneralLinearGroup.det g) : ℝ≥0∞) * lam S := by
  haveI : IsModuleTopology Rv Av := ⟨rfl⟩
  haveI : SecondCountableTopology Rv :=
    GroundTheory.Heights₂.Theta.SwmCone.secondCountableTopology_adicCompletion v
  have hd := GroundTheory.Heights₂.Theta.SwmCone.not_discreteTopology_adicCompletion (K := F) v
  let L : (Fin n → Av) ≃ₗ[Rv] (Fin n → Av) := (mulVecA v g).restrictScalars Rv
  let H : (Fin n → Av) ≃ₜ+ (Fin n → Av) :=
    { L.toAddEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap L.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap L.symm.toLinearMap }
  have hc := GroundTheory.Heights₂.Theta.WmSysEquiv.addEquivAddHaarChar_eq_absF_det hd L H (fun _ => rfl)
  haveI : T2Space (Fin n → Av) := inferInstance
  haveI : SecondCountableTopology (Fin n → Av) := inferInstance
  haveI : LocallyCompactSpace (Fin n → Av) := inferInstance
  haveI : SigmaCompactSpace (Fin n → Av) := inferInstance
  haveI : TopologicalSpace.PseudoMetrizableSpace (Fin n → Av) := by
    haveI : T3Space (Fin n → Av) := inferInstance
    infer_instance
  haveI : lam.Regular := inferInstance
  have h := addEquivAddHaarChar_smul_preimage lam (X := H '' S) H
  rw [Set.preimage_image_eq S H.injective] at h
  change lam (H '' S) = _
  rw [← h, ENNReal.smul_def, smul_eq_mul, hc, det_mulVecA, absF_eq_nnnorm]
  rfl
end GlobalTheory.CompanionTheory.LocalModule

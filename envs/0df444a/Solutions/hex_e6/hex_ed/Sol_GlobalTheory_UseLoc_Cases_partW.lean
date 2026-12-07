-- Prove2me | solution 1 for GlobalTheory.UseLoc.Cases.partW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:43:26.234285+00:00
-- url     : https://prove2.me/submissions/d12f9625-1392-4967-bc40-afa04831abb8

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_5d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLambdaPowerTorsionFieldModIntStatement
import Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCocyclesLocallyConstantKilledByUniformiserPow
import Definitions.hex_ba.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralTensorTorsionCocycleOfTorsionLocalStatement
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistedCharacterCocycleOfTorsionLocalCocycStatement
import Definitions.hex_32.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentationOfIntegralMatricesEqInvTwistedCharStatement
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBlochKatoReadOfTensorSelmerAddCoboundaryStatement
import Definitions.hex_67.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCoboundaryReadOfTwistedCharacterCoboundaryStatement
import Definitions.hex_ee.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedReadOfTrivialTwistCoboundaryOnSubgroStatement
import Definitions.hex_ba.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleExtensionTwistedWeilCoefficientsAdmissibl
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleExtensionConductorTwistedCharacterAdmissi
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedEnlargementCutCocyclesBlochKato
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ee.hex_aa.Thm_GlobalTheory_T_cocycleExtension_twistedWeilCoefficients_admissible
import Theorems.hex_56.hex_e2.Thm_GlobalTheory_T_cutCocycles_locallyConstant_killed_by_uniformiserPow
import Theorems.hex_30.hex_b9.Thm_GlobalTheory_T_exists_integralTensorTorsion_cocycle_of_torsion_localCocycle
import Theorems.hex_25.hex_d4.Thm_GlobalTheory_T_finite_lambdaPowerTorsionFieldModInt
import Theorems.hex_61.hex_55.Thm_GlobalTheory_T_isBlochKato_read_of_tensor_selmer_add_coboundary
import Theorems.hex_b1.hex_a1.Thm_GlobalTheory_T_representationOfIntegralMatrices_eq_inv_twistedChar_smul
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass
  GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.Cases
set_option maxHeartbeats 8000000
namespace GlobalTheory.UseLoc.Cases
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (i : D.nd.Loc)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
    (π : D.nd.X i) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (hA : CaseA (D.nbr i w hw).Kw C.LL) (lam : ↥(OL C.LL)), Irreducible lam →
    ∀ (θ : Br.G D.nbr i w hw →* (↥(OL C.LL))ˣ)
      (h w' η : ZMod (finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) → ℕ)
      (typ : ZMod (finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) → Bool)
      (U : ZMod (finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) → Multiset ℤ),
    tableLineDegreeTwo.TopCore (Br.PD D.loc D.nbr i w hw) (embC HW C hA) lam (IK (D.nbr i w hw).Kw) → 5 ≤ D.nd.l i →
    SetC HW r ρ π C hA lam θ h w' η typ U → GoodR D.nd i r → π ∈ D.nd.Z i → TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π →
    TruncatedSeriesCountingIdentities.FamilyContinuous i r →

    ∀ z ∈ cutCoc i w hw r Set.univ (WpO D.nd i ρ π),
      (fun g => liftQ C.le D.R.r (z g)) ∈ HfD (Br.PD D.loc D.nbr i w hw) (latC C (locOC C (WpO D.nd i ρ π))) := by
  intro D HW i r ρ π w hw C hA lam hlam θ h w' η typ U hTop h5 hSet hGood hπ hDec hCont z hz
  have h5' : 5 ≤ (Br.PD D.loc D.nbr i w hw).p := by rw [Br.PD_p]; exact h5
  have hT := hTop h5' D.R.t h w' η typ U (Fin D.R.r → ↥C.LL.1) (repV C (twistM (locOC C (WpO D.nd i ρ π)) θ))
    (latC C (twistM (locOC C (WpO D.nd i ρ π)) θ)) (chiT C θ) hSet.1
  obtain ⟨a, hZ, hk⟩ := GlobalTheory.T.cutCocycles_locallyConstant_killed_by_uniformiserPow D i r w hw C lam hlam hGood hCont (WpO D.nd i ρ π) z hz
  haveI := GlobalTheory.T.finite_lambdaPowerTorsionFieldModInt C.LL lam hlam a
  obtain ⟨z', hcoc, hz'⟩ := GlobalTheory.T.exists_integralTensorTorsion_cocycle_of_torsion_localCocycle D i w hw C lam hlam (locOC C (WpO D.nd i ρ π)) θ a
    (fun g => liftQ C.le D.R.r (z g)) hZ hk
  have hz'' : ∀ g, iotaW ↥C.LL.1 lam a D.R.r (z' g) = liftQ C.le D.R.r (z g) := hz'
  have hadm := GlobalTheory.T.cocycleExtension_twistedWeilCoefficients_admissible D HW i r ρ π w hw C hA lam hlam θ h w' η typ U hSet hGood hπ hDec hCont z hz a z' hcoc hz''
  have hin := ((hT ↥(Xq ↥C.LL.1 lam a)).1 (repV C (locOC C (WpO D.nd i ρ π)))
    (latC C (locOC C (WpO D.nd i ρ π))) (GlobalTheory.T.representationOfIntegralMatrices_eq_inv_twistedChar_smul D i w hw C (locOC C (WpO D.nd i ρ π)) θ) rfl z' hcoc).1 hadm
  have hr := GlobalTheory.T.isBlochKato_read_of_tensor_selmer_add_coboundary D i w hw C lam (locOC C (WpO D.nd i ρ π)) θ a z' hin
  have e : (fun g => liftQ C.le D.R.r (z g)) = fun g => iotaW ↥C.LL.1 lam a D.R.r (z' g) :=
    funext fun g => (hz'' g).symm
  rw [e]
  exact hr
end GlobalTheory.UseLoc.Cases

-- Prove2me | solution 1 for GlobalTheory.TripleResidual.admissible_at_of_irreducible_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:54:20.970136+00:00
-- url     : https://prove2.me/submissions/0095f1bb-a142-405c-a6be-d0b17290a925

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntSubMem
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_b9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentation
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapPrimeToPartFbar
import Definitions.hex_f5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfTraceEq
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Theorems.hex_09.hex_44.Thm_GlobalTheory_TripleResidual_span_eq_top_of_trace_eq
import Theorems.hex_c7.hex_dc.Thm_GlobalTheory_TripleResidual_trace_eq_of_charpoly_eq
import Theorems.hex_1c.hex_b0.Thm_GlobalTheory_TripleResidual_det_ne_zero_of_not_isRoot
import Theorems.hex_7b.hex_f7.Thm_GlobalTheory_TripleResidual_wildAt_of_isWild
import Theorems.hex_9c.hex_4c.Thm_GlobalTheory_TripleResidual_eq_one_of_wildAt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_59.hex_7f.Thm_GlobalTheory_BurnsideField_span_eq_top_of_span_map
import Theorems.hex_77.hex_3c.Thm_GlobalTheory_BurnsideField_span_mat_eq_top_of_isIrrSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f9.hex_30.Thm_GlobalTheory_InertiaTypePrimes_isOpen_ker_mapRep
import Theorems.hex_d7.hex_2e.Thm_GlobalTheory_TameLabels_odd_r
import Theorems.hex_de.hex_65.Thm_GlobalTheory_TraceFormNondegenerate_span_eq_top_of_trace_eq
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleResidual
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open GlobalTheory.TypeLeaf (WildOne FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (OnW IsBaseChange IsGaloisRepOf IsReduction Zbar GaloisReps GalE toFb)
open scoped Pointwise
variable {D : D7} (Y : NTw D.R D.host D.what₂ D.LL0 D.nd)
variable {Y}
namespace GlobalTheory.TripleResidual
theorem _root_.solution {i : Y.Tw} {s : Y.Sig i} {σ : D.what₂.FT} {w : D.what₂.places.Pl}
    {κ : IsLocalRing.ResidueField (Y.O0 i) →+* FbAt D w} (h : IsRowOfTriple Y i s σ w κ)
    (hirr : @Formalism.CyclotomicNorms.IrredOn _ _ ⟨D.what₂.places.resChar_prime w⟩ _ _ (D.ntypes.rbar σ w) ⊤)
    (htame : ∀ k, D.host.g k ≠ Y.l i → ∀ v ∈ placesOver D.host.E (D.host.g k), ∀ A : ValuationSubring D.nd.Om,
      IsPlaceOver A v → TameOff (D.ntypes.rbar σ w)
        ((Units.map (κ.comp (IsLocalRing.residue (Y.O0 i))).toMonoidHom).comp (BlochKatoReduction.Gen.chiS i s)) A) :
    BlochKatoReduction.Gen.ValuationStabilityAtRing Y i s := by
  have : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
  obtain ⟨-, -, hl, -, ⟨η, hη, hcp⟩, -⟩ := h
  let ρ := mapRep (κ.comp (IsLocalRing.residue (Y.O0 i))) (Y.rhoS i s)
  have hρ : ∀ g, ((ρ g : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (FbAt D w)) = (BlochKatoReduction.Gen.rbar Y i s g).map κ :=
    fun _ => rfl
  refine ⟨?_, fun k hk v hv A hA => ?_⟩
  · have hr : Nonempty (Fin D.R.r) := ⟨⟨0, (odd_r D.R).pos⟩⟩
    have h1 := GlobalTheory.BurnsideField.span_mat_eq_top_of_isIrrSub (D.ntypes.rbar σ w)
      ⟨top_ne_bot, fun _ _ _ => trivial, fun W _ hW => hirr W fun g _ => hW g⟩
    have h2 := span_eq_top_of_trace_eq ((Units.coeHom _).comp ρ)
      (twistM ((Units.coeHom _).comp (D.ntypes.rbar σ w)) η) (fun g => trace_eq_of_charpoly_eq (hcp g)) (by
        rw [eq_top_iff, ← h1, Submodule.span_le]
        rintro _ ⟨g, rfl⟩
        have := Submodule.smul_mem _ (((η g)⁻¹ : (FbAt D w)ˣ) : FbAt D w) (Submodule.subset_span (R := FbAt D w)
          (Set.mem_range_self (f := twistM ((Units.coeHom _).comp (D.ntypes.rbar σ w)) η) g))
        change (((η g)⁻¹ : (FbAt D w)ˣ) : FbAt D w) • ((η g : (FbAt D w)ˣ) : FbAt D w) •
          ((D.ntypes.rbar σ w g : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (FbAt D w)) ∈ _ at this
        rwa [smul_smul, Units.inv_mul, one_smul] at this)
    let := κ.toAlgebra
    exact GlobalTheory.BurnsideField.span_eq_top_of_span_map (K := FbAt D w) _ h2
  · have hvl : v ∉ placesOver D.host.E (Y.l i) := fun hm => by
      obtain ⟨a, b, hab⟩ : IsCoprime ((Y.l i : ℕ) : 𝓞 D.host.E) ((D.host.g k : ℕ) : 𝓞 D.host.E) :=
        Nat.Coprime.cast ((Nat.coprime_primes (Y.lPrime i).out (D.host.g_prime k)).2 hk.symm)
      refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      rw [← hab]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hv)
    obtain ⟨h1, t, ht, h2⟩ := htame k hk v hv A hA
    refine ⟨fun u hu => ?_, t, ht, det_ne_zero_of_not_isRoot κ _ _ ?_⟩
    · have hm : IsOpen (IsLocalRing.maximalIdeal (Y.O0 i) : Set (Y.O0 i)) := by
        simpa using (isAdic_iff.mp (Y.twistBaseCoefficientRing_isAdic i)).1 1
      have ho : IsOpen (ρ.ker : Set (GalE D)) := by
        refine Subgroup.isOpen_mono (fun g hg => ?_)
          (GlobalTheory.InertiaTypePrimes.isOpen_ker_mapRep _ hm _ (Y.rhoS_cont i s))
        have h3 : BlochKatoReduction.Gen.rbar Y i s g = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hg)
        rw [MonoidHom.mem_ker, Units.ext_iff, hρ, h3, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one]
      have h3 := eq_one_of_wildAt hA (hl ▸ hvl) ρ ho (wildAt_of_isWild hu) (by
        rw [hρ, hcp, hη v hvl A hA u hu.1, h1 u (wildAt_of_isWild hu), Units.val_one, Units.val_one, one_smul,
          Matrix.charpoly_one, Fintype.card_fin])
      apply Matrix.map_injective κ.injective
      change (BlochKatoReduction.Gen.rbar Y i s u).map κ = Matrix.map 1 κ
      rw [← hρ, h3, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one]
    · rw [hcp, hη v hvl A hA t ht, Units.val_one, one_smul]
      exact h2
end GlobalTheory.TripleResidual

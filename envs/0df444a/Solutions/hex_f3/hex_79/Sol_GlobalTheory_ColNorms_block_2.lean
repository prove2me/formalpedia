-- Prove2me | solution 2 for GlobalTheory.ColNorms.block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:42:08.115725+00:00
-- url     : https://prove2.me/submissions/220cb6ae-9c75-485a-8185-ed5f785b48f8

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMapCoeffSpaceOfJetStepPartitionTriplesStatement
import Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSqStatement
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAtZeroReindexEqTaylorCoefficientStatement
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFinsetLinearCombinationStatement
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicNumbersExtensionConjVacuumNormSqStatement
import Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTorsionTranslateCombinationEntireGaussianGroStatement
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationClosedUnderBoundedCombinationStatement
import Definitions.hex_25.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDualStatement
import Definitions.hex_8e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslatesStatement
import Definitions.hex_ba.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSemilocalHomLatticeClassesModStatement
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatSumThIndRegroupStatement
import Definitions.hex_cb.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuumStatement
import Definitions.hex_9e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGramPosSemidefAndNormAtPlaceStatement
import Definitions.hex_8c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetCConstMul
import Theorems.hex_79.hex_8d.Thm_GlobalTheory_ColNorms_sqAt_nonneg
import Theorems.hex_86.hex_8c.Thm_GlobalTheory_ColNorms_sqAt_smul
import Theorems.hex_80.hex_68.Thm_GlobalTheory_ColNorms_jetOp_sum
import Theorems.hex_a5.hex_66.Thm_GlobalTheory_ColNorms_jetC_const_mul
import Theorems.hex_98.hex_4f.Thm_GlobalTheory_ColNorms_cj_coe
import Theorems.hex_ae.hex_1a.Thm_GlobalTheory_ColNorms_toHost_back
import Theorems.hex_3d.hex_ff.Thm_GlobalTheory_ColNorms_diff_back
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e1.hex_85.Thm_GlobalTheory_ColNorms_IndPres_cj_coe
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_c1.hex_f5.Thm_GlobalTheory_T_conj_torsionTranslateCombination_entire_gaussianGrowth
import Theorems.hex_93.hex_63.Thm_GlobalTheory_T_cosetIndicatorTheta_torsionTranslates
import Theorems.hex_5d.hex_a4.Thm_GlobalTheory_T_derivAtZero_reindex_eq_taylor_coefficient
import Theorems.hex_c6.hex_a5.Thm_GlobalTheory_T_exists_algebraicNumbers_extension_conj_vacuum_normSq
import Theorems.hex_6d.hex_f6.Thm_GlobalTheory_T_exists_finset_latSum_thInd_eq_sum
import Theorems.hex_ab.hex_74.Thm_GlobalTheory_T_finite_semilocal_hom_lattice_classes_mod
import Theorems.hex_81.hex_6f.Thm_GlobalTheory_T_hermitianLatticeTransport_preserves_selfDual
import Theorems.hex_41.hex_4f.Thm_GlobalTheory_T_jetMap_coeffSpace_of_jetStepPartitionTriples
import Theorems.hex_45.hex_78.Thm_GlobalTheory_T_jetOperatorBound_at_embedding_of_complexOpNormSq
import Theorems.hex_f9.hex_71.Thm_GlobalTheory_T_jet_finset_linear_combination
import Theorems.hex_f6.hex_ec.Thm_GlobalTheory_T_presentation_closed_under_bounded_combination
import Theorems.hex_c5.hex_ee.Thm_GlobalTheory_T_thetaVectorUpToUnits_thMoved_of_thZero
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms
namespace GlobalTheory.ColNorms
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.BlockBound → ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (dl : ℂ) (B : Base D cc dl) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (t0 : ℂ), X.Ok → s.Ok → StandardLatticesGL3.Crv D cc dl → GL3Theta.IsTwoTorsionPointUnkilled D (TaylorLogMetric.lamOf D cc dl) t0 → (∀ τ, cD τ ≠ 0) → ∀ (a b : ℕ), a < b → Even (a * b) → StandardLatticesGL3.ThetaVectorUpToUnits D (TaylorLogMetric.tor0 D cc dl) t0 (StandardLatticesGL3.stdL D a) (StandardLatticesGL3.stdL D b) (B.thZero a b) → ∀ (lam nu : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b), (∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.StepWeights (lam τ) (nu τ) (lam' τ)) → ∀ (S SB : Finset (HeightOneSpectrum (𝓞 X.E))) (cA c c' : ℕ), 0 < cA → 0 < c → 0 < c' → (ambOf s B χ cD).IndAdd a b S (cA * (c * c')) → JetsInField (ambOf s B χ cD) a b S (cA * (c * c')) (fun τ => ∑ i, (nu τ).w i) → ∀ (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K) (L : Submodule (𝓞 X.E) (Sp X.E a)) (fr : Frs X.E a SB) (L' : Submodule (𝓞 X.E) (Sp X.E b)) (fr' : Frs X.E b SB), IsSdLat L → IsSdLat L' → ∀ (Ξ : HomE X.E a b → X.K) (β : ℝ), SmallDatum S L L' c Ξ β → ∀ (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] (hK : ∀ k, s.σ₀ k ∈ M) (ρ : M →ₐ[ℚ] ℂ), TaylorLogMetric.DataIn D B.tor M → (∀ τ, cD τ ∈ M) → TaylorLogMetric.CoefIn D (B.thZero a b) M → ‖((ρ : M →+* ℂ).comp (s.σ₀.codRestrict M hK)) (muInvDet sel SB mU mI L fr * (muInvDet sel SB mU mI L' fr')⁻¹)‖ ≤ 1 → CoefOpLe ((ρ : M →+* ℂ).comp (s.σ₀.codRestrict M hK)) lam lam' (kerOf (thDistC (ambOf s B χ cD) S SB (cA * (c * c')) sel mU mI lam lam' fun τ => GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.lastEntry (nu τ)) S cA (c * c') L fr L' fr' Ξ) (GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.tmax b nu (β * (c : ℝ) ^ (2 * (Module.finrank ℚ X.E * a * b)) * Real.sqrt (supConst D a b) * Real.exp (logThAt B M ρ a b / 2)) fun τ => Real.exp (logOmAt B cD M ρ (s.iT τ))) := by
  intro hB D X s cc dl B χ cD t0 hX hs hcrv ht0 hc0 a b hab hev hE0 lam nu lam' hst S SB cA c c' hcA hc hc' hInd hJ sel mU mI
    L fr L' fr' hL hL' Ξ β hΞ M _ hK ρ hD hcM hco hsc
  classical
  set A := ambOf s B χ cD with hA
  set σ : X.K →+* ℂ := (ρ : M →+* ℂ).comp (s.σ₀.codRestrict M hK) with hσ
  set κ := (A.chiF a b L L')⁻¹ with hκ
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hΞ.2.2 σ 0)
  obtain ⟨sd0, sdL⟩ := GlobalTheory.T.hermitianLatticeTransport_preserves_selfDual D X s hs a
  obtain ⟨sd0', sdL'⟩ := GlobalTheory.T.hermitianLatticeTransport_preserves_selfDual D X s hs b
  have hmv := GlobalTheory.T.thetaVectorUpToUnits_thMoved_of_thZero D cc dl B t0 hcrv ht0 a b _ _ (sdL L hL) (sdL' L' hL') hE0
  obtain ⟨ρ', hρ', hlam, harea, hnorm⟩ := GlobalTheory.T.exists_algebraicNumbers_extension_conj_vacuum_normSq D cc dl t0 hcrv ht0 M ρ hD
  have hnorm' := hnorm a b _ _ _ _ (sdL L hL) (sdL' L' hL') sd0 sd0' hev _ _ hmv hE0 hco
  have hdiff : ∀ (c₁ : ℕ) (x : HomE X.E a b), 0 < c₁ → Differentiable ℂ fun z => κ * A.thInd S L L' c₁ x z := by
    intro c₁ x h₁
    have h2 := (GlobalTheory.T.conj_torsionTranslateCombination_entire_gaussianGrowth D cc dl t0 hcrv ht0 a b _ _ (sdL L hL) (sdL' L' hL') hev _ _ _ hmv
      (GlobalTheory.T.cosetIndicatorTheta_torsionTranslates D X s cc dl B χ cD hX hs hcrv a b S L L' c₁ x hL hL' h₁) ρ').1
    have h3 := diff_back s _ h2
    rwa [toHost_back] at h3

  haveI := (GlobalTheory.T.finite_semilocal_hom_lattice_classes_mod X.E a b S L L' cA (c * c') hL.1 hL'.1 hcA (Nat.mul_pos hc hc')).1
  let Qt := ↥(divLat cA (homAt S L L')) ⧸ (mulLat (c * c') (homAt S L L')).comap (divLat cA (homAt S L L')).subtype
  letI : Fintype Qt := Fintype.ofFinite Qt
  let rep : Qt → ↥(divLat cA (homAt S L L')) := Function.surjInv (Submodule.Quotient.mk_surjective _)
  have hsum : ∀ {Y : Type} [AddCommMonoid Y] (f : HomE X.E a b → Y),
      latSum (divLat cA (homAt S L L')) (mulLat (c * c') (homAt S L L')) f = ∑ q : Qt, f (rep q) := fun f =>
    finsum_eq_sum_of_fintype _
  have hrep : ∀ q, ((rep q : HomE X.E a b)) ∈ divLat (cA * (c * c')) (homAt S L L') := by
    intro q
    have h1 : ((cA : ℕ) : 𝓞 X.E) • (rep q : HomE X.E a b) ∈ homAt S L L' := (rep q).2
    show (((cA * (c * c') : ℕ)) : 𝓞 X.E) • (rep q : HomE X.E a b) ∈ homAt S L L'
    rw [mul_comm cA, Nat.cast_mul, mul_smul]
    exact Submodule.smul_mem _ _ h1
  let J : (DVar X.Tau a b →₀ ℕ) → X.K := fun m => ∑ q : Qt, Ξ (rep q) * A.jetK S L L' (c * c') (rep q) m
  have hker : kerOf (thDistC A S SB (cA * (c * c')) sel mU mI lam lam' fun τ => GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.lastEntry (nu τ)) S cA (c * c')
      L fr L' fr' Ξ = (muInvDet sel SB mU mI L fr * (muInvDet sel SB mU mI L' fr')⁻¹) •
        jetOp lam lam' J fun τ => GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.lastEntry (nu τ) := by
    unfold kerOf
    rw [hsum, jetOp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold thDistC
    rw [if_pos ⟨Dvd.intro_left _ rfl, hrep q⟩, smul_comm]

  let F : VCx X.Tau a b → ℂ := fun z => ∑ q : Qt, s.σ₀ (Ξ (rep q)) * (κ * A.thInd S L L' (c * c') (rep q) z)
  have hJF : ∀ e, (∀ τ, ((degAt e τ : ℕ) : ℤ) = ∑ i, (nu τ).w i) → s.σ₀ (J e) = jetC A.cD F e := by
    intro e he
    rw [GlobalTheory.T.jet_finset_linear_combination X.Tau a b A.cD Qt Finset.univ _ _ (fun q _ => hdiff _ _ (Nat.mul_pos hc hc')) e, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, jetC_const_mul _ _ _ (hdiff _ _ (Nat.mul_pos hc hc'))]
    congr 1
    have h1 := hJ L L' (c * c') (rep q) ⟨hL, hL', Nat.mul_pos hc hc', Dvd.intro_left _ rfl, hrep q⟩ e (fun τ => by
      refine Eq.trans ?_ (he τ)
      unfold degAt
      congr)
    unfold Amb.jetK desc
    rw [dif_pos h1]
    exact h1.choose_spec
  obtain ⟨R, hRc, hR⟩ := GlobalTheory.T.exists_finset_latSum_thInd_eq_sum X A a b S L L' cA c c' (fun x => s.σ₀ (Ξ x)) hInd hL hL' hcA hc hc'
    (fun x hx => hΞ.1 x fun h => hx (by rw [h, map_zero])) (fun x y hy => by rw [hΞ.2.1 x y hy])
  have hF : toHost s F = fun w => ∑ x ∈ R, s.σ₀ (Ξ x) * toHost s (fun z => κ * A.thInd S L L' c x z) w := by
    funext w
    have h1 := hR fun τ => w (s.iT τ)
    rw [hsum] at h1
    show ∑ q : Qt, s.σ₀ (Ξ (rep q)) * (κ * _) = ∑ x ∈ R, s.σ₀ (Ξ x) * (κ * _)
    simp only [mul_left_comm _ κ, ← Finset.mul_sum]
    exact congrArg _ h1
  have hKQ : ∀ k, s.σ₀ k ∈ TaylorLogMetric.Qbar := fun k => (hρ' _ (hK k)).1
  have hpres := GlobalTheory.T.presentation_closed_under_bounded_combination D (TaylorLogMetric.tor0 D cc dl) a b (s.lat L) (s.lat L') _ _ R (fun x => s.σ₀ (Ξ x)) _ _ β hβ
    (fun x _ => GlobalTheory.T.cosetIndicatorTheta_torsionTranslates D X s cc dl B χ cD hX hs hcrv a b S L L' c x hL hL' hc)
    (fun x _ => ⟨hKQ _, fun ρ₁ => by
      have h1 := hΞ.2.2 ((ρ₁ : TaylorLogMetric.Qbar →+* ℂ).comp (s.σ₀.codRestrict TaylorLogMetric.Qbar hKQ)) x
      have h2 := cj_coe TaylorLogMetric.Qbar ρ₁ ⟨s.σ₀ (Ξ x), hKQ _⟩
      exact h2 ▸ h1⟩)
  rw [← hF] at hpres
  obtain ⟨hFd, hFQ, F', hF'd, hF't, hF'b⟩ := GlobalTheory.T.conj_torsionTranslateCombination_entire_gaussianGrowth D cc dl t0 hcrv ht0 a b _ _ (sdL L hL) (sdL' L' hL') hev _ _ _ hmv hpres ρ'
  rw [hnorm', hlam] at hF'b
  set ar := TaylorLogMetric.area (TaylorLogMetric.lamConj M ρ (TaylorLogMetric.lamOf D cc dl)) with har
  let cD' : X.Tau → ℂ := fun τ => ρ (TaylorLogMetric.liftM M (cD (s.iT τ)))
  have hcD' : ∀ τ, cD' τ ≠ 0 := fun τ => by
    have h1 : TaylorLogMetric.liftM M (cD (s.iT τ)) = ⟨cD (s.iT τ), hcM _⟩ := dif_pos (hcM _)
    show ρ _ ≠ 0
    rw [h1, map_ne_zero]
    exact fun h => hc0 _ (congrArg Subtype.val h)
  have hJ' : ∀ e, (∀ τ, ((degAt e τ : ℕ) : ℤ) = ∑ i, (nu τ).w i) →
      σ (J e) = jetC cD' (fun z : VCx X.Tau a b => F' fun τ => z (s.iT.symm τ)) e := by
    intro e he
    have h1 : σ (J e) = StandardLatticesGL3.cj TaylorLogMetric.Qbar ρ' (s.σ₀ (J e)) := by
      rw [(hρ' _ (hK _)).2]
      exact (cj_coe M ρ ⟨_, hK _⟩).symm
    rw [h1, hJF e he, ← toHost_back s F]
    unfold jetC
    rw [GlobalTheory.T.derivAtZero_reindex_eq_taylor_coefficient D X.Tau s.iT a b _ hFd, GlobalTheory.T.derivAtZero_reindex_eq_taylor_coefficient D X.Tau s.iT a b _ hF'd, hF't]
    have hq : ∀ τ, cD (s.iT τ) ∈ TaylorLogMetric.Qbar := fun τ => (hρ' _ (hcM _)).1
    have h2 := cj_coe TaylorLogMetric.Qbar ρ' ((e.prod fun k n => (⟨cD (s.iT k.1), hq _⟩ : TaylorLogMetric.Qbar) ^ n) *
      ((e.prod fun _ n => (n.factorial : TaylorLogMetric.Qbar)) * ⟨_, hFQ (Finsupp.equivMapDomain (s.iT.prodCongr (Equiv.refl (Fin b × Fin a))) e)⟩))
    have h3 : ∀ τ, ρ' ⟨cD (s.iT τ), hq τ⟩ = cD' τ := fun τ => (cj_coe TaylorLogMetric.Qbar ρ' ⟨_, hq τ⟩).symm.trans (hρ' _ (hcM _)).2
    refine Eq.trans (congrArg _ ?_) (h2.trans ?_)
    · simp only [Finsupp.prod, IntermediateField.coe_mul, IntermediateField.coe_prod, IntermediateField.coe_pow]
      simp [hA, ambOf]
    · simp only [Finsupp.prod, map_mul, map_prod, map_pow, map_natCast, h3]
      rw [← cj_coe TaylorLogMetric.Qbar ρ']
  have hr : 0 < Real.pi / ar := div_pos Real.pi_pos harea
  have hblock := hB X.Tau a b hab.le lam nu lam' hst (fun h => absurd h hab.ne) (fun _ => Real.sqrt (Real.pi / ar))
    (fun τ => Real.exp (logOmAt B cD M ρ (s.iT τ))) cD' (fun _ => Real.sqrt_pos.2 hr) (fun _ => Real.exp_pos _) (fun τ => by
      have h1 : 0 < ‖cD' τ‖ := norm_pos_iff.2 (hcD' τ)
      unfold logOmAt TaylorLogMetric.logMet
      rw [Real.exp_neg, one_div, inv_inv, Real.exp_log (by show 0 < Real.pi * ‖cD' τ‖ ^ 2 / ar; positivity), norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr.le]
      show _ = Real.pi * ‖cD' τ‖ ^ 2 / ar
      ring)
    (fun z : VCx X.Tau a b => F' fun τ => z (s.iT.symm τ))
    (β * (c : ℝ) ^ (2 * (Module.finrank ℚ X.E * a * b)) * Real.sqrt (supConst D a b) * Real.exp (logThAt B M ρ a b / 2))
    (diff_back s _ hF'd) (fun z => by
      have hsup : 0 ≤ supConst D a b := by
        unfold supConst Host.rdE
        positivity
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      refine (hF'b _).trans ?_
      have e1 : Real.pi * (∑ τ, ∑ i, ∑ j, ‖z (s.iT.symm τ) i j‖ ^ 2) / ar =
          GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.unitSq (fun _ => Real.sqrt (Real.pi / ar)) z := by
        unfold GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.unitSq
        rw [s.iT.symm.sum_comp fun τ => ∑ i, ∑ j, ‖z τ i j‖ ^ 2]
        simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr.le, ← Finset.mul_sum]
        ring
      have e2 : ∀ y : ℝ, Real.exp (y / 2) ^ 2 = Real.exp y := fun y => by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have b1 : (R.card : ℝ) * β * (c : ℝ) ^ (Module.finrank ℚ X.E * a * b) ≤ β * (c : ℝ) ^ (2 * (Module.finrank ℚ X.E * a * b)) := by
        have h1 : (R.card : ℝ) ≤ (c : ℝ) ^ (Module.finrank ℚ X.E * a * b) := by exact_mod_cast hRc
        calc _ ≤ (c : ℝ) ^ (Module.finrank ℚ X.E * a * b) * β * (c : ℝ) ^ (Module.finrank ℚ X.E * a * b) := by gcongr
          _ = _ := by ring
      have b2 := Real.le_exp_log (TaylorLogMetric.normSq D (TaylorLogMetric.torConj D (TaylorLogMetric.tor0 D cc dl) M ρ)
        (TaylorLogMetric.La D (TaylorLogMetric.torConj D (TaylorLogMetric.tor0 D cc dl) M ρ) (StandardLatticesGL3.stdL D a) (StandardLatticesGL3.stdL D b)) (TaylorLogMetric.fnConj D M ρ (B.thZero a b)))
      rw [e1]
      calc _ ≤ (β * (c : ℝ) ^ (2 * (Module.finrank ℚ X.E * a * b))) ^ 2 * (supConst D a b * Real.exp (logThAt B M ρ a b) *
            Real.exp (GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.unitSq (fun _ => Real.sqrt (Real.pi / ar)) z)) := by
            refine mul_le_mul (pow_le_pow_left₀ (by positivity) b1 2) ?_ ?_ (by positivity)
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b2 hsup) (Real.exp_pos _).le
            · refine mul_nonneg (mul_nonneg hsup ?_) (Real.exp_pos _).le
              unfold TaylorLogMetric.normSq
              exact MeasureTheory.integral_nonneg fun _ => by positivity
        _ = _ := by
            rw [mul_pow _ (Real.exp _), mul_pow _ (Real.exp _), mul_pow _ (Real.sqrt _), e2, e2, Real.sq_sqrt hsup]
            ring)
  have hbc := GlobalTheory.T.jetOperatorBound_at_embedding_of_complexOpNormSq X.K σ X.Tau a b lam nu lam' hst (GlobalTheory.T.jetMap_coeffSpace_of_jetStepPartitionTriples X.K X.Tau a b hab lam nu lam' hst)
    (GlobalTheory.T.jetMap_coeffSpace_of_jetStepPartitionTriples ℂ X.Tau a b hab lam nu lam' hst) J _ hJ' _ hblock
  intro x
  rw [hker, LinearMap.smul_apply, sqAt_smul]
  refine le_trans ?_ (hbc x)
  refine mul_le_of_le_one_left (sqAt_nonneg _ _ _) ?_
  exact pow_le_one₀ (norm_nonneg _) hsc
end GlobalTheory.ColNorms

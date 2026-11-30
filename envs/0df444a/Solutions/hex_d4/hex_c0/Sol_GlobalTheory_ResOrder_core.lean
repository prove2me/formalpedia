-- Prove2me | solution 1 for GlobalTheory.ResOrder.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:37.74186+00:00
-- url     : https://prove2.me/submissions/8354d9f4-0589-4f54-ac84-a338bb407ebc

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_80.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotXPowSuccDvdDetOfFirstOrderKernelEqZeroStatement
import Definitions.hex_b1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNotXPowDvdAdjugateOfFirstOrderKernelStatement
import Definitions.hex_0f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LaurentDegenerationFirstOrderKernelStatement
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankKerMapLeOfFirstOrderKernelExtStatement
import Definitions.hex_dd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitCoeffOfNotXPowDvdLineStatement
import Definitions.hex_36.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameLocalRelationDualNumberCocycleStatement
import Definitions.hex_ad.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAndResidualTrivComplexConjStatement
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelaxedResidualSelmerMemUnrelaxedStatement
import Definitions.hex_a9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixComputesTwistedSelmerResidualTransferStatement
import Definitions.hex_0e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerDeterminantOrderBound
import Theorems.hex_c0.hex_87.Thm_GlobalTheory_ResOrder_exists_ev
import Theorems.hex_e7.hex_c7.Thm_GlobalTheory_ResOrder_aeval_eps
import Theorems.hex_b5.hex_26.Thm_GlobalTheory_ResOrder_exists_isDual
import Theorems.hex_78.hex_56.Thm_GlobalTheory_ResOrder_l_mem
import Theorems.hex_e3.hex_6b.Thm_GlobalTheory_ResOrder_map_eq_one
import Theorems.hex_e2.hex_39.Thm_GlobalTheory_ResOrder_red_triv
import Theorems.hex_14.hex_20.Thm_GlobalTheory_ResOrder_exists_dualHom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_af.Thm_GlobalTheory_T_continuous_and_residualTriv_complexConj
import Theorems.hex_59.hex_78.Thm_GlobalTheory_T_finrank_ker_map_le_of_first_order_kernel_ext
import Theorems.hex_2d.hex_27.Thm_GlobalTheory_T_laurent_degeneration_first_order_kernel
import Theorems.hex_59.hex_51.Thm_GlobalTheory_T_matrixComputesTwistedSelmer_residual_transfer
import Theorems.hex_c5.hex_9e.Thm_GlobalTheory_T_relaxedResidualSelmer_mem_unrelaxed
import Theorems.hex_cd.hex_3b.Thm_GlobalTheory_T_tame_local_relation_dualNumber_cocycle
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_TwistDet_antiHom_cConj
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply
import Theorems.hex_6b.hex_3a.Thm_GlobalTheory_TwistDet_over_refl
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.ResOrder
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
set_option maxHeartbeats 1000000
namespace GlobalTheory.ResOrder
theorem _root_.solution (hT : TameQuotient) (hG : GalHyp bkP i s) (hF : FirstHalf i s) (hR : Recip bkP i s)
    {M R : ℕ} {P : Fin R ⊕ Fin R → PlE D.host} {d : Fin R ⊕ Fin R → (GE N →* Multiplicative (ZMod (X.l i ^ M)))}
    {φ φ' : Fin R → GE N} {Q : Finset (PlE D.host)} (hM : 1 ≤ M) (hP : Position i s M P d φ φ') (hQ : IsQ P Q)
    {a : ℕ} (Φ : Matrix (Fin a) (Fin a) (MvPolynomial (Fin R ⊕ Fin R) (X.O0 i)))
    (hC : Computes bkP i s M d Q (Φ.map (toLam X i M (Fin R ⊕ Fin R)))) {e : ℕ} (he : e ≤ 1)
    (hcor : Corank bkP i s φ φ' e) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (X.O0 i) K) (b : Fin R ⊕ Fin R → K) (Ψ : Matrix (Fin a) (Fin a) (Polynomial K)),
      IsRes i K ∧ Ψ = Φ.map (MvPolynomial.aeval fun q => Polynomial.C (b q) * Polynomial.X) ∧
      (∀ x0 x1 : Fin (e + 1) → Fin a → K, (∀ j, (Ψ.map fun p => p.coeff 0).mulVec (x0 j) = 0 ∧
        (Ψ.map fun p => p.coeff 1).mulVec (x0 j) + (Ψ.map fun p => p.coeff 0).mulVec (x1 j) = 0) →
        ¬ LinearIndependent K x0) ∧
      Module.finrank K (LinearMap.ker (Ψ.map fun p => p.coeff 0).mulVecLin) ≤ 2 * D.R.r * R + e := by
  classical
  obtain ⟨hAux, ⟨z, L, -, -, hSt⟩, hPa⟩ := id hP
  obtain ⟨hcont, hcj⟩ := GlobalTheory.T.continuous_and_residualTriv_complexConj D N X
  have hcj := hcj i s hG.2.2.1
  have hφ' : ∀ a, φ' a = cConj X (φ a) := fun a => AlgEquiv.ext (hPa a).2.2
  let k := IsLocalRing.ResidueField (X.O0 i)
  letI : TopologicalSpace k := ⊥
  haveI : DiscreteTopology k := ⟨rfl⟩
  have hk : IsRes i k := fun x hx => (IsLocalRing.residue_eq_zero_iff x).2 hx
  have hsurj : Function.Surjective (algebraMap (X.O0 i) k) := IsLocalRing.residue_surjective
  have hchar : ∀ (K : Type) [Field K] [Algebra (X.O0 i) K], IsRes i K → ((X.l i : ℕ) : K) = 0 := fun K _ _ h => by
    have := h _ (l_mem i)
    rwa [map_natCast] at this
  haveI : CharP k (X.l i) := (CharP.charP_iff_prime_eq_zero Fact.out).2 (hchar k hk)
  have hloc := fun a : Fin R => GlobalTheory.T.tame_local_relation_dualNumber_cocycle hT D.host.E N.Om (X.l i) M (N.plOm.1 (P (.inr a))) (P (.inr a)) (N.plOm.2 _)
    (fun h => (hAux.1 (.inr a) _ (over_refl _)).2.2.2.1 (X.twistExcludedPlaces_contains_residueChar i h)) hM (hAux.1 (.inr a) _ (over_refl _)).2.2.2.2.2
    (d (.inr a)) (hAux.2.2 _).1 ((hAux.2.2 _).2.2.2.2 _ (over_refl _) _ (N.plOm.2 _)) (φ a) (hPa a).2.1
  choose γ hγI hγd hγ using hloc
  have hφD : ∀ a, φ a ∈ DecV N (P (.inr a)) := fun a => (hPa a).2.1.1
  have hγD : ∀ a, γ a ∈ DecV N (P (.inr a)) := fun a => Ine_le_Dec _ (hγI a)
  obtain ⟨ρ, hρ⟩ := exists_isDual i s
  obtain ⟨c, hc⟩ := hR k hk ρ hρ M R P d φ φ' Q hM hP hQ γ (fun a => cConj X (γ a))
    fun a => ⟨hγI a, hγd a, cConj_apply X _⟩
  obtain ⟨c0, hc0⟩ := hcor k hk hsurj ρ hρ
  let aug : abelian₂ X i M (Fin R ⊕ Fin R) →ₐ[X.O0 i] k := MonoidAlgebra.lift (X.O0 i) _ _ 1
  have haug : ∀ δ, aug (MonoidAlgebra.of (X.O0 i) _ δ) = 1 := fun δ => by simp [aug]
  obtain ⟨E, hEi, hEs, hEz⟩ := GlobalTheory.T.matrixComputesTwistedSelmer_residual_transfer D N X bkP i s M _ d Q a _ hC k (hchar k hk) hsurj aug haug
  have hev : ∀ g, ResTriv i s g → ∃ ev : H1 (red i k (Tgl i s)) →ₗ[k] (Fin D.R.r → k),
      ∀ z : Z1 (red i k (Tgl i s)), ev (cl z) = z.1 g := fun g hg => exists_ev _ g (red_triv hk hg)
  choose ev hev using hev
  have tγ : ∀ a, ResTriv i s (γ a) := fun a => (hPa a).1 _ (hγD a)
  have tφ : ∀ a, ResTriv i s (φ a) := fun a => (hPa a).1 _ (hφD a)
  let sl : Fin R → k := fun a => c0 a / c a
  let t : H1 (red i k (Tgl i s)) →ₗ[k] (Fin R → (Fin D.R.r → k) × (Fin D.R.r → k)) :=
    LinearMap.pi fun a => (ev _ (tγ a)).prod (ev _ (hcj _ (tγ a)))
  let u : H1 (red i k (Tgl i s)) →ₗ[k] (Fin R → (Fin D.R.r → k) × (Fin D.R.r → k)) :=
    LinearMap.pi fun a => sl a • (ev _ (tφ a)).prod (ev _ (hcj _ (tφ a)))
  have ht : ∀ z a, t (cl z) a = (z.1 (γ a), z.1 (cConj X (γ a))) := fun z a => Prod.ext (hev _ _ z) (hev _ _ z)
  have hu : ∀ z a, u (cl z) a = (sl a • z.1 (φ a), sl a • z.1 (cConj X (φ a))) := fun z a =>
    Prod.ext (congrArg (sl a • ·) (hev _ _ z)) (congrArg (sl a • ·) (hev _ _ z))
  have hdeg : ∀ x0 x1 : Fin (e + 1) → LinearMap.ker ((Φ.map (toLam X i M (Fin R ⊕ Fin R))).map aug).mulVecLin,
      (∀ j, (t.comp E) (x0 j) = 0 ∧ (t.comp E) (x1 j) = (u.comp E) (x0 j)) → ¬ LinearIndependent k x0 := by
    intro x0 x1 hx hli
    choose z0 hz0 using fun j => Submodule.Quotient.mk_surjective _ (E (x0 j))
    choose z1 hz1 using fun j => Submodule.Quotient.mk_surjective _ (E (x1 j))
    simp only [LinearMap.comp_apply, ← hz0, ← hz1] at hx
    refine hc0 z0 (fun j => ?_) (fun j y hy => ?_) ?_
    · refine GlobalTheory.T.relaxedResidualSelmer_mem_unrelaxed D N X bkP i s hF k hk M R P d φ φ' Q hM hP hQ (z0 j) (by rw [cl, hz0]; exact hEs _) fun a σ hσ => ?_
      have h0 := congrFun (hx j).1 a
      rw [ht] at h0
      have hlc : IsLocallyConstant (z0 j).1 := (IsLocallyConstant.iff_continuous _).2 (z0 j).2.1
      refine ⟨(hγ a k _ (z0 j).1 hlc fun g hg h _ => ?_).1 (congrArg Prod.fst h0) σ hσ,
        (hγ a k _ (fun g => (z0 j).1 (cConj X g)) (hlc.comp_continuous hcont) fun g hg h _ => ?_).1
          (congrArg Prod.snd h0) σ hσ⟩
      · rw [(z0 j).2.2, red_triv hk ((hPa a).1 g hg)]
      · rw [map_mul, (z0 j).2.2, red_triv hk (hcj _ ((hPa a).1 g hg))]
    · rw [← hc (z1 j) y (by rw [cl, hz1]; exact hEs _) hy]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 := congrFun (hx j).2 a
      rw [ht, hu] at h1
      have e0 : c0 a = c a * sl a := (mul_div_cancel₀ _ (c a).ne_zero).symm
      have h2 : (z1 j).1 (γ a) = sl a • (z0 j).1 (φ a) := congrArg Prod.fst h1
      have h3 : (z1 j).1 (cConj X (γ a)) = sl a • (z0 j).1 (cConj X (φ a)) := congrArg Prod.snd h1
      rw [form, form, h2, h3, hφ', smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, e0]
      ring
    · have := hli.map' E (LinearMap.ker_eq_bot.2 hEi)
      have e1 : (fun j => cl (z0 j)) = E ∘ x0 := funext hz0
      rwa [e1]
  obtain ⟨K, _, _, σ, hK⟩ := GlobalTheory.T.laurent_degeneration_first_order_kernel k
  letI : Algebra (X.O0 i) K := ((algebraMap k K).comp (algebraMap (X.O0 i) k)).toAlgebra
  haveI : IsScalarTower (X.O0 i) k K := IsScalarTower.of_algebraMap_eq' rfl
  have hKr : IsRes i K := fun x hx => by
    rw [IsScalarTower.algebraMap_apply (X.O0 i) k K, hk x hx, map_zero]
  haveI : CharP K (X.l i) := (CharP.charP_iff_prime_eq_zero Fact.out).2 (hchar K hKr)
  let cst : ZMod (X.l i ^ M) →+* K := ZMod.castHom (dvd_pow_self _ (by omega)) K
  let β : Fin R → K := fun a => σ * algebraMap k K (sl a)
  let b : Fin R ⊕ Fin R → K :=
    Sum.elim (fun a => 1 - ∑ j, β j * cst (Multiplicative.toAdd (d (.inr j) (φ a)))) β
  obtain ⟨th, hth, hthF⟩ := exists_dualHom i M (Fin R ⊕ Fin R) K cst b
  have hfst : ∀ y, (th y).fst = algebraMap k K (aug y) := by
    have : (((TrivSqZeroExt.fstHom K K K).restrictScalars (X.O0 i)).comp th) =
        (IsScalarTower.toAlgHom (X.O0 i) k K).comp aug := by
      refine MonoidAlgebra.algHom_ext (fun δ => ?_) (Subsingleton.elim _ _)
      have h1 := hth δ
      have h2 := haug δ
      simp only [MonoidAlgebra.of_apply] at h1 h2
      simp [h1, h2]
    exact fun y => DFunLike.congr_fun this y
  have h0 : ((Φ.map (MvPolynomial.aeval fun q => Polynomial.C (b q) * Polynomial.X)).map fun p : Polynomial K => p.coeff 0) =
      ((Φ.map (toLam X i M (Fin R ⊕ Fin R))).map aug).map (algebraMap k K) := by
    ext p q
    simp only [Matrix.map_apply]
    rw [← hfst, hthF, (aeval_eps _).1]
  refine ⟨K, inferInstance, inferInstance, b, _, hKr, rfl, fun x0 x1 hx => ?_, ?_⟩
  swap
  · rw [h0]
    refine (GlobalTheory.T.finrank_ker_map_le_of_first_order_kernel_ext k K a e _ _ (t.comp E) (u.comp E) hdeg).trans (le_of_eq ?_)
    simp only [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine hK a e _ _ (t.comp E) (u.comp E) he hdeg x0 fun j π => ?_
  have hB : ∀ x ∈ IsLocalRing.maximalIdeal (X.O0 i), algebraMap (X.O0 i) (DualNumber K) x = 0 := fun x hx => by
    rw [IsScalarTower.algebraMap_apply (X.O0 i) K (DualNumber K), hKr x hx, map_zero]
  obtain ⟨w, hwc, hw, hwf⟩ := hEz (DualNumber K) th (by simpa using hB _ (l_mem i))
    (fun c => TrivSqZeroExt.inl (x0 j c) + TrivSqZeroExt.inr (x1 j c)) (by
      funext p
      have a0 := congrFun (hx j).1 p
      have a1 := congrFun (hx j).2 p
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, Pi.zero_apply] at a0 a1 ⊢
      ext
      · simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, hthF, (aeval_eps _).1]
        simpa using a0
      · simp only [TrivSqZeroExt.snd_sum, DualNumber.snd_mul, hthF, (aeval_eps _).1, (aeval_eps _).2]
        simpa [Finset.sum_add_distrib, add_comm] using a1)
  let lam : GE N → K := fun g => -∑ q, b q * cst (Multiplicative.toAdd (d q g))
  have hlam : ∀ g, th ((delInv i M d g : (abelian₂ X i M (Fin R ⊕ Fin R))ˣ) : abelian₂ X i M (Fin R ⊕ Fin R)) =
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (lam g) := fun g => by
    have : ((delInv i M d g : (abelian₂ X i M (Fin R ⊕ Fin R))ˣ) : abelian₂ X i M (Fin R ⊕ Fin R)) =
        MonoidAlgebra.of (X.O0 i) _ (delAll X i M d g)⁻¹ := rfl
    rw [this, hth]
    simp [lam, delAll]
  have hlamm : ∀ g h, lam (g * h) = lam g + lam h := fun g h => by
    simp only [lam, map_mul, toAdd_mul, map_add, mul_add, Finset.sum_add_distrib, neg_add]
  have hlamc : IsLocallyConstant lam := by
    have h1 : ∀ q, IsLocallyConstant (d q) := fun q => by
      letI : TopologicalSpace (Multiplicative (ZMod (X.l i ^ M))) := ⊥
      haveI : DiscreteTopology (Multiplicative (ZMod (X.l i ^ M))) := ⟨rfl⟩
      rw [IsLocallyConstant.iff_continuous]
      refine continuous_of_continuousAt_one (d q) ?_
      rw [ContinuousAt, map_one, nhds_discrete (Multiplicative (ZMod (X.l i ^ M))), Filter.tendsto_pure]
      exact (hAux.2.2 q).1.mem_nhds (d q).ker.one_mem
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have := Filter.eventually_all.2 fun q => (h1 q).eventually_eq g
    filter_upwards [this] with g' hg'
    simp only [lam, hg']
  have hlamcj : ∀ g, lam (cConj X g) = -lam g := fun g => by
    have : ∀ q, d q (cConj X g) = (d q g)⁻¹ := fun q => antiHom_cConj X (hAux.2.2 q).2.1 g
    simp only [lam, this, toAdd_inv, map_neg, mul_neg, Finset.sum_neg_distrib]
  have hlamφ : ∀ a, lam (φ a) = -1 := fun a => by
    have : ∀ b', d (.inl b') (φ a) = Multiplicative.ofAdd (if a = b' then 1 else 0) := fun b' => hSt.2 a b' _ (hPa a).2.1
    simp [lam, b, this, apply_ite cst]
    ring
  have hlamγ : ∀ a, lam (γ a) = -β a := fun a => by
    have : ∀ q, q ≠ .inr a → d q (γ a) = 1 := fun q hq =>
      (hAux.2.2 q).2.2.2.1 _ (fun h => hq (hAux.2.1 _ _ h)) _ (N.plOm.2 _) _ (hγI a)
    simp only [lam]
    rw [Finset.sum_eq_single (.inr a) (fun q _ hq => by simp [this q hq]) (by simp), hγd]
    simp [b]
  have key : ∀ (a) (ψ : GE N →* GE N), Continuous ψ → (∀ g ∈ DecV N (P (.inr a)), ResTriv i s (ψ g)) →
      lam (ψ (γ a)) • (fun c => (w (ψ (φ a)) c).fst) = lam (ψ (φ a)) • fun c => (w (ψ (γ a)) c).fst := fun a ψ hψ hψt => by
    have hw' : ∀ g ∈ DecV N (P (.inr a)), ∀ h c, w (ψ (g * h)) c =
        w (ψ g) c + (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (lam (ψ g))) * w (ψ h) c := fun g hg h c => by
      rw [map_mul, hw, map_eq_one hB (hψt g hg), hlam, Matrix.one_mulVec]
      rfl
    refine (hγ a K (Fin D.R.r → K) (fun g c => (w (ψ g) c).fst)
      ((hwc.comp_continuous hψ).comp fun v c => (v c).fst) fun g hg h _ => ?_).2 (fun g => lam (ψ g))
      (fun g c => (w (ψ g) c).snd) (hlamc.comp_continuous hψ) ((hwc.comp_continuous hψ).comp fun v c => (v c).snd)
      (fun g _ h _ => by simp only [map_mul, hlamm]) fun g hg h _ => ?_
    · funext c
      beta_reduce
      rw [hw' g hg]
      simp
    · funext c
      beta_reduce
      rw [hw' g hg]
      simp [add_assoc]
  have hf : ∀ π : K →ₗ[k] k, ∃ (x' : LinearMap.ker ((Φ.map (toLam X i M (Fin R ⊕ Fin R))).map aug).mulVecLin)
      (z' : Z1 (red i k (Tgl i s))), (∀ c, x'.1 c = π (x0 j c)) ∧ (∀ g c, z'.1 g c = π (w g c).fst) ∧ E x' = cl z' :=
    fun π => by
    obtain ⟨x', z', h1, h2, h3⟩ := hwf (π.toAddMonoidHom.comp (TrivSqZeroExt.fstHom K K K).toAddMonoidHom) fun y b => by
      show π (th y * b).fst = aug y * π b.fst
      rw [TrivSqZeroExt.fst_mul, hfst, ← Algebra.smul_def, map_smul, smul_eq_mul]
    refine ⟨x', z', fun c => (h1 c).trans ?_, h2, h3⟩
    show π (TrivSqZeroExt.fst _) = _
    simp
  obtain ⟨x, zx, hx1, hx2, hx3⟩ := hf π
  obtain ⟨x', zx', hx1', hx2', hx3'⟩ := hf (π.comp (LinearMap.mulLeft k σ))
  refine ⟨x, x', hx1, hx1', funext fun a => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx3, hx3', ht, hu]
  have fin : ∀ g h : GE N, (∀ c, (w g c).fst = β a * (w h c).fst) → zx.1 g = sl a • zx'.1 h := fun g h hh => by
    funext c
    rw [hx2, Pi.smul_apply, hx2', hh, ← map_smul, Algebra.smul_def]
    simp only [β, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    congr 1
    ring
  refine Prod.ext (fin _ _ fun c => ?_) (fin _ _ fun c => ?_)
  · have := congrFun (key a (MonoidHom.id _) continuous_id (hPa a).1) c
    simp only [MonoidHom.id_apply, hlamφ, hlamγ, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  · have := congrFun (key a (cConj X) hcont fun g hg => hcj _ ((hPa a).1 g hg)) c
    simp only [hlamcj, hlamφ, hlamγ, Pi.smul_apply, smul_eq_mul] at this
    linear_combination -this
end GlobalTheory.ResOrder

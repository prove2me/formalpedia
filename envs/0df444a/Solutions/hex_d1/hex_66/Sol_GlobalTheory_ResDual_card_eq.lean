-- Prove2me | solution 1 for GlobalTheory.ResDual.card_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:53:46.804417+00:00
-- url     : https://prove2.me/submissions/792eb54a-7639-44e5-a90d-3ef2a08033cb

import Mathlib
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityFiniteDiscreteModulesStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDualBlochKatoOfOrthogonalResidualStatement
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBlochKatoLatticeDualOrthogonalStatement
import Definitions.hex_d0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBaseChangeCoefficientFieldStatement
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetupStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_6a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDual
import Theorems.hex_6f.hex_02.Thm_GlobalTheory_ResDual_red_apply
import Theorems.hex_da.hex_65.Thm_GlobalTheory_ResDual_dot_equiv
import Theorems.hex_09.hex_8d.Thm_GlobalTheory_ResDual_h0_red
import Theorems.hex_52.hex_a0.Thm_GlobalTheory_ResDual_h0_red_dual
import Theorems.hex_96.hex_cd.Thm_GlobalTheory_ResDual_cupCob_of_mk_eq_zero
import Theorems.hex_10.hex_a6.Thm_GlobalTheory_ResDual_residue_globalCyclotomicCharacter
import Theorems.hex_69.hex_97.Thm_GlobalTheory_ResDual_Tmat_eq_one
import Theorems.hex_3c.hex_6c.Thm_GlobalTheory_ResDual_nrComplexPlaces_host
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_25.hex_d9.Thm_GlobalTheory_PrimeToInertia_contAction_repOn
import Theorems.hex_f0.hex_fc.Thm_GlobalTheory_PrimeToInertia_continuous_Tdual
import Theorems.hex_4d.hex_02.Thm_GlobalTheory_PrimeToInertia_continuous_Tmat
import Theorems.hex_17.hex_ef.Thm_GlobalTheory_PrimeToInertia_l_mem
import Theorems.hex_88.hex_e6.Thm_GlobalTheory_PrimeToInertia_local_cohomology_vanishes
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ResOrth_red_apply
import Theorems.hex_8a.hex_40.Thm_GlobalTheory_T_local_count_of_setup
import Theorems.hex_61.hex_d5.Thm_GlobalTheory_T_local_duality_finite_discrete_modules
import Theorems.hex_dd.hex_58.Thm_GlobalTheory_T_mem_dualBlochKato_of_orthogonal_residual
import Theorems.hex_9d.hex_84.Thm_GlobalTheory_T_residualBlochKato_lattice_dual_orthogonal
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.ResDual
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
set_option maxHeartbeats 1600000
namespace GlobalTheory.ResDual
theorem _root_.solution (hPT : PoitouTateTotallyComplex) (hLF : LocalFiniteness) (hLD : LocalTateDuality) (hLE : LocalEulerChar)
    (hGF : GlobalFiniteness) (hGE : GlobalEulerChar) (h4 : Gen.ArchimedeanSignatureMatching) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i)
    (h : GalHyp bkP i s) [TopologicalSpace (IsLocalRing.ResidueField (X.O0 i))]
    [DiscreteTopology (IsLocalRing.ResidueField (X.O0 i))] (ρ : GE N →* GL (Fin D.R.r) (X.O0 i)) (hρ : IsDual i s ρ) :
    Finite (selOn bkP i (Tgl i s) (1 : GE N →* (IsLocalRing.ResidueField (X.O0 i))ˣ) (IsLocalRing.ResidueField (X.O0 i)) ∅) ∧
    Finite (selOn bkP i ρ (1 : GE N →* (IsLocalRing.ResidueField (X.O0 i))ˣ) (IsLocalRing.ResidueField (X.O0 i)) ∅) ∧
    Nat.card (selOn bkP i (Tgl i s) (1 : GE N →* (IsLocalRing.ResidueField (X.O0 i))ˣ)
      (IsLocalRing.ResidueField (X.O0 i)) ∅) =
    Nat.card (selOn bkP i ρ (1 : GE N →* (IsLocalRing.ResidueField (X.O0 i))ˣ) (IsLocalRing.ResidueField (X.O0 i)) ∅) := by
  classical
  have hl : (X.l i).Prime := Fact.out
  have : Finite (IsLocalRing.ResidueField (X.O0 i)) := X.twistBaseCoefficientRing_residueField_finite i
  have : CharP (IsLocalRing.ResidueField (X.O0 i)) (X.l i) := (CharP.charP_iff_prime_eq_zero hl).2 (by
    rw [← map_natCast (IsLocalRing.residue (X.O0 i)), IsLocalRing.residue_eq_zero_iff]
    exact GlobalTheory.PrimeToInertia.l_mem i)
  have : IsCMField D.host.E := D.host.isCMField_hostE
  have hres : IsRes i (IsLocalRing.ResidueField (X.O0 i)) := fun x hx => (IsLocalRing.residue_eq_zero_iff _).2 hx
  have hsurj : Function.Surjective (algebraMap (X.O0 i) (IsLocalRing.ResidueField (X.O0 i))) := IsLocalRing.residue_surjective
  have hloc : IsLocalHom (algebraMap (X.O0 i) (IsLocalRing.ResidueField (X.O0 i))) := inferInstanceAs (IsLocalHom (IsLocalRing.residue (X.O0 i)))
  have hr : 2 ≤ D.R.r := le_trans (by norm_num) h.2.2.2.2.2.2
  have htors : ∀ b : (IsLocalRing.ResidueField (X.O0 i)), ∃ n, ∀ x ∈ IsLocalRing.maximalIdeal (IsLocalRing.ResidueField (X.O0 i)) ^ n, x • b = 0 := fun b => ⟨1, fun x hx => by
    rw [pow_one, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hx
    rw [hx, zero_smul]⟩
  have hker : IsOpen (((1 : GE N →* ((IsLocalRing.ResidueField (X.O0 i)))ˣ).ker : Subgroup (GE N)) : Set (GE N)) := by
    rw [MonoidHom.ker_one]; exact isOpen_univ
  have hc : ContAction (red i (IsLocalRing.ResidueField (X.O0 i)) (Tgl i s)) := GlobalTheory.PrimeToInertia.contAction_repOn (X.twistBaseCoefficientRing_isAdic i) _
    (by simp_rw [Tgl_coe]; exact GlobalTheory.PrimeToInertia.continuous_Tmat i s) _ hker htors
  have hc' : ContAction (red i (IsLocalRing.ResidueField (X.O0 i)) ρ) := GlobalTheory.PrimeToInertia.contAction_repOn (X.twistBaseCoefficientRing_isAdic i) _
    (by simp_rw [hρ _]; exact GlobalTheory.PrimeToInertia.continuous_Tdual i s) _ hker htors
  let Sl : Finset (PlE D.host) := (X.S0 i).filter (· ∈ placesOver D.host.E (X.l i))
  let Sp : Finset (PlE D.host) := (X.S0 i).filter (· ∈ Spl (X := X) i)
  have hSl : ∀ v, v ∈ Sl ↔ v ∈ placesOver D.host.E (X.l i) := fun v =>
    ⟨fun hv => (Finset.mem_filter.1 hv).2, fun hv => Finset.mem_filter.2 ⟨X.twistExcludedPlaces_contains_residueChar i hv, hv⟩⟩
  have hSp : ∀ v, v ∈ Sp ↔ v ∈ Spl (X := X) i := fun v =>
    ⟨fun hv => (Finset.mem_filter.1 hv).2, fun hv => Finset.mem_filter.2 ⟨by
      rcases hv.1 with h1 | h1
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h1
        exact X.placesOver_subset_exceptional i j hj
      · exact X.primes_subset_exceptional i h1, hv⟩⟩
  have hdis : Disjoint Sl Sp := Finset.disjoint_left.2 fun v h1 h2 => ((hSp v).1 h2).2 ((hSl v).1 h1)
  have hnot : ∀ v ∉ Sl ∪ Sp, v ∉ placesOver D.host.E (X.l i) ∧ v ∉ Spl (X := X) i := fun v hv => by
    rw [Finset.mem_union, not_or, hSl, hSp] at hv
    exact hv
  have van := fun v (hv : v ∈ Spl (X := X) i) => GlobalTheory.PrimeToInertia.local_cohomology_vanishes D N X bkP i s h v hv (IsLocalRing.ResidueField (X.O0 i)) 1 hker
    (fun g => ⟨0, by simp⟩) (IsLocalRing.ResidueField (X.O0 i)) htors (Tgl i s) (Or.inl rfl)
  have cl : ∀ (τ : GE N →* GL (Fin D.R.r) (X.O0 i)) v, v ∈ placesOver D.host.E (X.l i) →
      Formalism.GaloisCohomology.bkCond (red i (IsLocalRing.ResidueField (X.O0 i)) τ) N.plOm (X.l i) (Spl i ∪ ↑(∅ : Finset (PlE D.host))) (bkOn bkP i τ 1 (IsLocalRing.ResidueField (X.O0 i))) v =
        bkOn bkP i τ 1 (IsLocalRing.ResidueField (X.O0 i)) v := fun τ v hv => if_pos hv
  have cp : ∀ (τ : GE N →* GL (Fin D.R.r) (X.O0 i)) v, v ∈ Spl (X := X) i →
      Formalism.GaloisCohomology.bkCond (red i (IsLocalRing.ResidueField (X.O0 i)) τ) N.plOm (X.l i) (Spl i ∪ ↑(∅ : Finset (PlE D.host))) (bkOn bkP i τ 1 (IsLocalRing.ResidueField (X.O0 i))) v = ⊤ :=
    fun τ v hv => (if_neg hv.2).trans (if_pos (Or.inl hv))
  have cu : ∀ (τ : GE N →* GL (Fin D.R.r) (X.O0 i)) v, v ∉ Sl ∪ Sp →
      Formalism.GaloisCohomology.bkCond (red i (IsLocalRing.ResidueField (X.O0 i)) τ) N.plOm (X.l i) (Spl i ∪ ↑(∅ : Finset (PlE D.host))) (bkOn bkP i τ 1 (IsLocalRing.ResidueField (X.O0 i))) v =
        Formalism.GaloisCohomology.unrAt (red i (IsLocalRing.ResidueField (X.O0 i)) τ) (N.plOm.1 v) :=
    fun τ v hv => (if_neg (hnot v hv).1).trans (if_neg (by simpa using (hnot v hv).2))
  obtain ⟨f1, f2, e⟩ := GlobalTheory.T.local_duality_finite_discrete_modules hPT hLF hGF hGE D.host.E N.Om (X.l i) (IsLocalRing.ResidueField (X.O0 i)) (Fin D.R.r → (IsLocalRing.ResidueField (X.O0 i))) (Fin D.R.r → (IsLocalRing.ResidueField (X.O0 i)))
    (red i (IsLocalRing.ResidueField (X.O0 i)) (Tgl i s)) (red i (IsLocalRing.ResidueField (X.O0 i)) ρ) (fun g => algebraMap (X.O0 i) (IsLocalRing.ResidueField (X.O0 i)) ((eps0 X i g : (X.O0 i)ˣ) : X.O0 i))
    (dotProductBilin (IsLocalRing.ResidueField (X.O0 i)) (IsLocalRing.ResidueField (X.O0 i))) hc hc' (residue_globalCyclotomicCharacter i)
    (fun x hx => funext fun a => by simpa using hx (Pi.single a 1))
    (fun y hy => funext fun a => by simpa using hy (Pi.single a 1))
    (dot_equiv (IsLocalRing.ResidueField (X.O0 i)) hρ) (Sl ∪ Sp) N.plOm (fun v hv => Finset.mem_union_left _ ((hSl v).2 hv))
    (fun v hv B hB σ hσ => LinearMap.ext fun m => by
      rw [red_apply, Tgl_coe, Tmat_eq_one h (hnot v hv).1 (hnot v hv).2 B hB σ hσ,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, Module.End.one_apply])
    _ _ (cu (Tgl i s)) (cu ρ) (fun v hv y => by
      rcases Finset.mem_union.1 hv with hv | hv
      · rw [hSl] at hv
        rw [cl _ v hv, cl _ v hv]
        exact ⟨fun hy x hx => GlobalTheory.T.residualBlochKato_lattice_dual_orthogonal hLD D N X bkP i s h (IsLocalRing.ResidueField (X.O0 i)) hres ρ hρ v hv x y hx hy,
          GlobalTheory.T.mem_dualBlochKato_of_orthogonal_residual D N X bkP i s h (IsLocalRing.ResidueField (X.O0 i)) hres hsurj ρ hρ v hv y⟩
      · rw [hSp] at hv
        rw [cp _ v hv, cp _ v hv]
        refine ⟨fun _ x _ => cupCob_of_mk_eq_zero _ _ _ _ (fun g => dot_equiv (IsLocalRing.ResidueField (X.O0 i)) hρ g.1) x y ?_, fun _ => Submodule.mem_top⟩
        exact (van v hv).2.1.elim _ _)
  refine ⟨f1, f2, ?_⟩
  have hset : Setup bkP i s (1 : GE N →* ((IsLocalRing.ResidueField (X.O0 i)))ˣ) ∅ :=
    ⟨h, hloc, Module.Finite.of_surjective (Algebra.linearMap (X.O0 i) (IsLocalRing.ResidueField (X.O0 i))) hsurj, hker, fun g => ⟨0, by simp⟩,
      fun _ _ _ _ _ _ => rfl, by simp, fun _ _ _ _ _ _ => rfl⟩
  have cnt := GlobalTheory.T.local_count_of_setup hLF hLD hLE h4 D N X bkP i s (IsLocalRing.ResidueField (X.O0 i)) 1 ∅ hset (IsLocalRing.ResidueField (X.O0 i)) inferInstance
  have hSl' : placesOver D.host.E (X.l i) = (Sl : Set (PlE D.host)) := Set.ext fun v => (hSl v).symm
  rw [hSl', finprod_mem_coe_finset, finprod_mem_coe_finset] at cnt
  rw [Finset.prod_union hdis, Finset.prod_union hdis, h0_red hr h.2.1.1, h0_red_dual hr h.2.1.1 hρ,
    Finset.prod_eq_one (s := Sp) (fun v hv => by rw [(van v ((hSp v).1 hv)).1]; simp),
    Finset.prod_eq_one (s := Sp) (fun v hv => by
      have := (van v ((hSp v).1 hv)).2.1
      exact Nat.card_unique),
    Finset.prod_congr rfl (fun v hv => congrArg (fun L : Submodule (IsLocalRing.ResidueField (X.O0 i)) _ => Nat.card L) (cl (Tgl i s) v ((hSl v).1 hv))),
    cnt, nrComplexPlaces_host, Nat.card_fun, Nat.card_fin, ← pow_mul, mul_comm D.R.r] at e
  have hpos : 0 < (∏ v ∈ Sl, Nat.card (H0 ((repOn (Tgl i s) (1 : GE N →* ((IsLocalRing.ResidueField (X.O0 i)))ˣ) (IsLocalRing.ResidueField (X.O0 i))).comp (DecV N v).subtype))) *
      Nat.card (IsLocalRing.ResidueField (X.O0 i)) ^ (D.R.f * D.R.r) :=
    mul_pos (Finset.prod_pos fun v _ => Nat.card_pos) (pow_pos Nat.card_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  simp only [Nat.card_unique, mul_one] at e
  rw [← mul_assoc]
  exact e
end GlobalTheory.ResDual

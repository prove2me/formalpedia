-- Prove2me | solution 1 for GlobalTheory.BaseSen.sen_eq_rootMultiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:52:32.151944+00:00
-- url     : https://prove2.me/submissions/41b89665-7d73-4efd-82b1-21ea07e24aaf

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Definitions.hex_67.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GmultTransport
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_14.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultisetBaseLatticeEqJumpsMod
import Theorems.hex_ab.hex_89.Thm_GlobalTheory_BaseSen_X_smul_eq
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_5b.Thm_GlobalTheory_PhiGam_Model_gmult_top_bot
import Theorems.hex_84.hex_f0.Thm_GlobalTheory_PhiGam_SenAdd_gmult_transport
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.BaseSen
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.BaseSen
theorem _root_.solution {m : ℕ} (g : V →ₗ[k] V) (e : Fin m → V) (he : LinearIndependent k⟦X⟧ e)
    (N : Submodule k⟦X⟧ V) (hN : N = Submodule.span k⟦X⟧ (Set.range e)) (h1 : ∀ y ∈ N, nab g y ∈ N)
    (h2 : ∀ y ∈ sh 1 N, nab g y ∈ sh 1 N) (M : Matrix (Fin m) (Fin m) k)
    (hM : ∀ j, nab g (e j) - ∑ j', M j' j • e j' ∈ sh 1 N) (x : k) :
    sen g N x = M.charpoly.rootMultiplicity x := by
  subst hN
  set N := Submodule.span k⟦X⟧ (Set.range e) with hN
  let b : Module.Basis (Fin m) k⟦X⟧ N := Module.Basis.span he
  have hb : ∀ j, (b j : V) = e j := fun j => congrArg Subtype.val (Module.Basis.span_apply he j)
  let P : Submodule k V := N.restrictScalars k
  let T : Module.End k P := (nab g).restrict (p := P) (q := P) h1
  let Q : Submodule k P := ((sh 1 N).restrictScalars k).comap P.subtype
  let r : P →ₗ[k] (Fin m → k) :=
    { toFun := fun y j => PowerSeries.constantCoeff (b.repr ⟨y.1, y.2⟩ j)
      map_add' := fun y z => by
        funext j
        have : (⟨(y + z).1, (y + z).2⟩ : N) = ⟨y.1, y.2⟩ + ⟨z.1, z.2⟩ := rfl
        change PowerSeries.constantCoeff (b.repr _ j) = _
        rw [this]; simp
      map_smul' := fun c y => by
        funext j
        have : (⟨(c • y).1, (c • y).2⟩ : N) = (PowerSeries.C c : k⟦X⟧) • ⟨y.1, y.2⟩ := by
          apply Subtype.ext
          exact (algebraMap_smul k⟦X⟧ c y.1).symm
        change PowerSeries.constantCoeff (b.repr _ j) = _
        rw [this]; simp }
  have hr : ∀ (y : P) j, r y j = PowerSeries.constantCoeff (b.repr ⟨y.1, y.2⟩ j) := fun _ _ => rfl
  have hker : ∀ y : P, r y = 0 ↔ y ∈ Q := by
    intro y
    constructor
    · intro h
      have : ∀ j, ∃ c, b.repr ⟨y.1, y.2⟩ j = PowerSeries.X * c := fun j =>
        PowerSeries.X_dvd_iff.2 (by rw [← hr, h]; rfl)
      choose c hc using this
      refine mem_sh_iff_exists.2 ⟨_, (∑ j, c j • b j).2, ?_⟩
      rw [← X_smul_eq]
      have h3 := b.sum_repr ⟨y.1, y.2⟩
      simp only [hc, mul_smul, ← Finset.smul_sum] at h3
      exact congrArg Subtype.val h3
    · intro h
      obtain ⟨z, hz, hzy⟩ := mem_sh_iff_exists.1 h
      rw [← X_smul_eq] at hzy
      funext j
      have : (⟨y.1, y.2⟩ : N) = (PowerSeries.X : k⟦X⟧) • ⟨z, hz⟩ := Subtype.ext hzy.symm
      rw [hr, this, map_smul]; simp
  have heN : ∀ j, e j ∈ P := fun j => Submodule.subset_span ⟨j, rfl⟩
  let s : (Fin m → k) →ₗ[k] P := Fintype.linearCombination k fun j => (⟨e j, heN j⟩ : P)
  have hrs : ∀ c, r (s c) = c := by
    intro c
    have : r ∘ₗ s = LinearMap.id := by
      refine (Pi.basisFun k (Fin m)).ext fun j => ?_
      funext j'
      have h3 : (⟨e j, heN j⟩ : N) = b j := Subtype.ext (hb j).symm
      simp [s, hr, h3, Finsupp.single_apply, Pi.single_apply, eq_comm]
    exact LinearMap.congr_fun this c
  have hTQ : ∀ y ∈ Q, T y ∈ Q := fun y hy => h2 _ hy
  have hint : ∀ y, r (T y) = Matrix.toLin' M (r y) := by
    intro y
    have h3 : y - s (r y) ∈ Q := (hker _).1 (by rw [map_sub, hrs, sub_self])
    have h4 := (hker _).2 (hTQ _ h3)
    rw [map_sub, map_sub, sub_eq_zero] at h4
    rw [h4]
    have : r ∘ₗ T ∘ₗ s = Matrix.toLin' M := by
      refine (Pi.basisFun k (Fin m)).ext fun j => ?_
      have h5 : T (s (Pi.single j 1)) - s (fun j' => M j' j) ∈ Q := by
        have := hM j
        convert this using 1
        simp [Q, T, s, Fintype.linearCombination_apply, P, Pi.single_apply]
        rfl
      have h6 := (hker _).2 h5
      rw [map_sub, sub_eq_zero, hrs] at h6
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, h6]
      funext j'; simp
    exact LinearMap.congr_fun this (r y)
  have e1 : gmult T ⊤ Q x = sen g N x :=
    SenAdd.gmult_transport T (nab g) P.subtype (fun _ => rfl) ⊤ Q P _ (fun _ _ => trivial) le_top h2
      (fun y _ => y.2) (fun _ _ => Iff.rfl) (fun z hz => ⟨⟨z, hz⟩, trivial, by simp⟩) x
  have e2 : gmult T ⊤ Q x = gmult (Matrix.toLin' M) ⊤ ⊥ x :=
    SenAdd.gmult_transport T _ r hint ⊤ Q ⊤ ⊥ (fun _ _ => trivial) le_top (fun y hy => by simp_all)
      (fun _ _ => trivial) (fun y _ => hker y) (fun z _ => ⟨s z, trivial, by simp [hrs]⟩) x
  rw [← e1, e2, Model.gmult_top_bot, LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin']
end GlobalTheory.BaseSen

-- Prove2me | solution 1 for GlobalTheory.GLp.OneLabel.label_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:27:51.796699+00:00
-- url     : https://prove2.me/submissions/e5bd1447-1632-454b-bd44-d554de1620b2

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_f6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariantStatement
import Definitions.hex_f6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CartanDecomposition
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducible
import Theorems.hex_ff.hex_bd.Thm_GlobalTheory_GLp_OneLabel_exists_descend
import Theorems.hex_54.hex_34.Thm_GlobalTheory_GLp_OneLabel_map_asAlgebraHom
import Theorems.hex_7a.hex_1d.Thm_GlobalTheory_GLp_OneLabel_asAlgebraHom_eq_sum
import Theorems.hex_92.hex_9a.Thm_GlobalTheory_GLp_OneLabel_eq_zero_of_mem_ker
import Theorems.hex_fe.hex_5f.Thm_GlobalTheory_GLp_OneLabel_opp
import Theorems.hex_34.hex_47.Thm_GlobalTheory_GLp_OneLabel_dg_neg
import Theorems.hex_af.hex_10.Thm_GlobalTheory_GLp_OneLabel_red_surj
import Theorems.hex_f1.hex_3c.Thm_GlobalTheory_GLp_OneLabel_exists_par
import Theorems.hex_61.hex_5f.Thm_GlobalTheory_GLp_OneLabel_mem_principalCongruenceFixedVectors_iff
import Theorems.hex_8f.hex_81.Thm_GlobalTheory_GLp_OneLabel_fixK1_stable
import Theorems.hex_4d.hex_fb.Thm_GlobalTheory_GLp_OneLabel_cartan
import Theorems.hex_a4.hex_93.Thm_GlobalTheory_GLp_OneLabel_finiteIndex_stab
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3a.hex_f5.Thm_GlobalTheory_GLp_Model_mem_principalCongruenceFixedVectors_iff
import Theorems.hex_79.hex_27.Thm_GlobalTheory_T_harishChandraSeriesCentralIdempotent_laws
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.OneLabel
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.GLp.OneLabel
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (L : LabelDatum g), 5 ≤ g → Green → ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) ℚ_[g]) V), IsIrrRep π → ∀ f f', HasLab L π f → HasLab L π f' → f = f' := by
  intro g _ L h5 hG n V _ _ π hπ f f' ⟨v, hv, hf⟩ ⟨v', hv', hf'⟩
  obtain ⟨-, hc, -⟩ := GlobalTheory.T.harishChandraSeriesCentralIdempotent_laws g L h5 hG n
  let ρ : Representation ℂ (GL (Fin n) ℤ_[g]) V := π.comp (inc g n)
  let S := (red g n).ker
  obtain ⟨σ, hσ⟩ := exists_descend (red g n) red_surj
    (ρ.subrepresentation (fixK1 π) (fun k v hv => fixK1_stable π k v hv))
    (fun s hs u => Subtype.ext ((mem_principalCongruenceFixedVectors_iff π _).1 u.2 s hs))
  have hσ' : ∀ k (u : fixK1 π), (σ (red g n k) u : V) = π (inc g n k) u := fun k u => by rw [hσ]; rfl
  obtain ⟨τ, hτ⟩ := exists_descend (red g n) red_surj (ρ.toCoinvariants S) (fun s hs u => by
    obtain ⟨u, rfl⟩ := Representation.Coinvariants.mk_surjective _ u
    exact Representation.Coinvariants.mk_self_apply (ρ.comp S.subtype) ⟨s, hs⟩ u)
  set mk := Representation.Coinvariants.mk (ρ.comp S.subtype) with hmk
  have hτ' : ∀ k u, τ (red g n k) (mk u) = mk (π (inc g n k) u) := fun k u => by rw [hτ]; rfl
  have hact : ∀ a (u : fixK1 π), (σ.asAlgebraHom a u : V) = actK π a u := by
    intro a u
    rw [asAlgebraHom_eq_sum, actK]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lift, ← hσ', Function.rightInverse_invFun red_surj x]
  have hv0 : v ≠ 0 := by rintro rfl; simp at hf
  have hinj : ∀ u : fixK1 π, mk u = 0 → (u : V) = 0 := by
    intro u hu
    refine eq_zero_of_mem_ker (ρ.comp S.subtype) (fun w => ?_) u (fun s => (mem_principalCongruenceFixedVectors_iff π _).1 u.2 s s.2)
      ((Representation.Coinvariants.mk_eq_zero _).1 hu)
    obtain ⟨N, hN, h⟩ := finiteIndex_stab π hπ v hv hv0 w
    exact ⟨N.subgroupOf S, inferInstance, fun k hk => h k hk⟩
  let Φ := τ.asAlgebraHom (eSerC L n f') ∘ₗ mk
  have hΦ : Φ v' ≠ 0 := by
    intro h
    apply hf'
    rw [← hact _ ⟨v', hv'⟩]
    apply hinj
    rw [← h]
    refine map_asAlgebraHom σ τ (mk ∘ₗ (fixK1 π).subtype) (fun x u => ?_) _ ⟨v', hv'⟩
    obtain ⟨k, rfl⟩ := red_surj x
    simp [hσ', hτ']
  let Z : Submodule ℂ V := ⨅ x, LinearMap.ker (Φ ∘ₗ π x)
  have hZ : ∀ u, u ∈ Z ↔ ∀ x, Φ (π x u) = 0 := fun u => by simp [Z, Submodule.mem_iInf]
  have hZ0 : Z = ⊥ := by
    refine (hπ.2 Z fun x u hu => ?_).resolve_right fun h => hΦ ?_
    · rw [hZ] at hu ⊢
      intro y
      simpa using hu (y * x)
    · simpa using (hZ v').1 (h ▸ Submodule.mem_top) 1
  obtain ⟨x, hx⟩ : ∃ x, Φ (π x (actK π (eSerC L n f) v)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (by simpa [hZ0] using (hZ _).2 h)
  obtain ⟨k, k', a, rfl⟩ := cartan x
  let T := mk ∘ₗ π (dg g a) ∘ₗ (fixK1 π).subtype
  have hT : ∀ u : fixK1 π, T u = mk (π (dg g a) u) := fun _ => rfl
  have hconj : ∀ s s' : GL (Fin n) ℤ_[g], dg g a * inc g n s = inc g n s' * dg g a →
      ∀ w, T (σ (red g n s) w) = τ (red g n s') (T w) := by
    intro s s' e w
    rw [hT, hT, hσ', hτ', ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply]
  refine opp L h5 hG _ _ σ τ T (-a) f f' ?_ ?_ ?_ (σ (red g n k') ⟨v, hv⟩) ?_
  · intro u hu w
    obtain ⟨s, s', rfl, h1, e⟩ := exists_par a u 1 (fun i j h => by
      rw [hu i j (by simp; omega), Matrix.one_apply_ne (by rintro rfl; omega)]) (fun i j => by
      split_ifs with h
      · rw [hu i j (by simp; omega)]; rfl
      · exact Matrix.one_apply_ne (by rintro rfl; exact h rfl))
    rw [hconj s s' e, h1]; simp
  · intro u hu w
    obtain ⟨s, s', rfl, h1, e⟩ := exists_par (-a) u 1 (fun i j h => by
      rw [hu i j (by omega), Matrix.one_apply_ne (by rintro rfl; omega)]) (fun i j => by
      split_ifs with h
      · rw [hu i j (by omega)]; rfl
      · exact Matrix.one_apply_ne (by rintro rfl; exact h rfl))
    have e2 : dg g a * inc g n s' = inc g n s * dg g a := by
      rw [dg_neg] at e
      have : inc g n s' = (dg g a)⁻¹ * inc g n s * dg g a := by rw [e]; group
      rw [this]; group
    rw [← hconj s' s e2, h1]; simp
  · intro m hm w
    obtain ⟨s, s', h1, h2, e⟩ := exists_par a m m (fun i j h => hm i j (by simp; omega)) (fun i j => by
      split_ifs with h
      · rfl
      · exact hm i j (by simpa using h))
    have := hconj s s' e w
    rwa [h1, h2] at this
  · intro h
    apply hx
    rw [central_comm σ _ (hc f), hT, hσ', hact] at h
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    change τ.asAlgebraHom _ (mk _) = 0
    rw [← hτ', central_comm τ _ (hc f'), h, map_zero]
end GlobalTheory.GLp.OneLabel

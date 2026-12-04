-- Prove2me | solution 1 for GlobalTheory.Hk3.LatModel.exists_locPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:58:20.954099+00:00
-- url     : https://prove2.me/submissions/46721530-716b-4bad-94ef-35b8138a185e

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Hk3_LatModel_exists_model
import Theorems.hex_6e.hex_e5.Thm_GlobalTheory_Hk3_LatModel_exists_psi
import Theorems.hex_93.hex_ef.Thm_GlobalTheory_Hk3_LatModel_v_two
import Theorems.hex_5a.hex_da.Thm_GlobalTheory_Hk3_LatModel_unitary_gl1_unit_valuation
import Theorems.hex_34.hex_7b.Thm_GlobalTheory_Hk3_LatModel_local_hermitian_form_gl1
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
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
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.LatModel
open Classical
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.Hk3.LatModel
theorem _root_.solution [CharZero L] {ϖ : L} {σ : L →+* L} {q : ℕ} (h : Formalism.UG.IsUnramInv ϖ σ q) (hq : Odd q) :
    ∃ (δ : L) (ψ : AddChar L ℂ) (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (ρ : Matrix (Fin 1) (Fin 1) L → Module.End ℂ M)
      (ω : Formalism.UG.UJ σ ((1 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) × Formalism.UG.UJ σ ((1 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) →* Module.End ℂ M) (s : M),
      LocPair ϖ σ q δ 1 1 ψ ρ ω ∧ s ≠ 0 ∧ LocVac ρ s ∧ Submodule.span ℂ (Set.range fun x => ρ x s) = ⊤ ∧
        ∃ x, ρ x s ∉ Submodule.span ℂ {s} := by
  have h2 := v_two h hq
  obtain ⟨hσ, hv, hϖσ, hϖ, ⟨x0, -, hx0⟩, -, -⟩ := id h
  have hmem : ∀ a : L, a ∈ Formalism.UG.intL L ↔ Valued.v a ≤ 1 := fun a => Iff.rfl
  have hϖi : Valued.v ϖ⁻¹ = WithZero.exp 1 := by
    rw [map_inv₀, hϖ]; rfl
  have hϖn : ϖ⁻¹ ∉ Formalism.UG.intL L := by
    rw [hmem, hϖi, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_psi ϖ hϖn
  set δ := σ x0 - x0 with hδ
  have hσδ : σ δ = -δ := by rw [hδ, map_sub, hσ]; ring
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0] at hx0; simp at hx0
  let A : AddSubgroup (Matrix (Fin 1) (Fin 1) L) := (Formalism.UG.intL L).toAddSubgroup.comap (Matrix.entryAddMonoidHom L 0 0)
  have hAm : ∀ u, u ∈ A ↔ Valued.v (u 0 0) ≤ 1 := fun u => Iff.rfl
  have hAm' : ∀ u : Matrix (Fin 1) (Fin 1) L, (∀ i j, u i j ∈ Formalism.UG.intL L) ↔ u ∈ A := fun u =>
    ⟨fun hu => hu 0 0, fun hu i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact hu⟩
  let c : Matrix (Fin 1) (Fin 1) L → Matrix (Fin 1) (Fin 1) L → ℂ := fun x y =>
    ψ ((locH σ δ (1 : GL (Fin 1) L) (1 : GL (Fin 1) L) x y + σ (locH σ δ (1 : GL (Fin 1) L) (1 : GL (Fin 1) L) x y)) / 2)
  have hc : ∀ x y, c x y = ψ (δ * (σ (y 0 0) * x 0 0 - y 0 0 * σ (x 0 0)) / 2) := by
    intro x y
    simp only [c, local_hermitian_form_gl1, map_mul, hσ, hσδ]
    congr 1; ring
  let U := Formalism.UG.UJ σ ((1 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L)
  let a : U × U → Matrix (Fin 1) (Fin 1) L → Matrix (Fin 1) (Fin 1) L := fun p x =>
    ((p.2 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) * x * (((p.1 : GL (Fin 1) L)⁻¹ : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L)
  have ha0 : ∀ p (_ : Matrix (Fin 1) (Fin 1) L), ∃ t : L, σ t * t = 1 ∧ Valued.v t = 1 ∧ ∀ x, a p x 0 0 = t * x 0 0 := by
    intro p
    obtain ⟨e1, e2⟩ := unitary_gl1_unit_valuation hv p.2
    obtain ⟨f1, f2⟩ := unitary_gl1_unit_valuation hv p.1⁻¹
    refine fun _ => ⟨(p.2 : GL (Fin 1) L) 0 0 * ((p.1⁻¹ : U) : GL (Fin 1) L) 0 0, ?_, by rw [map_mul, e2, f2, one_mul], fun x => ?_⟩
    · rw [map_mul]; linear_combination e1 * (σ (((p.1⁻¹ : U) : GL (Fin 1) L) 0 0) * ((p.1⁻¹ : U) : GL (Fin 1) L) 0 0) + f1
    · simp only [a, Matrix.mul_apply, Fin.sum_univ_one, Fin.default_eq_zero, Finset.univ_unique, Finset.sum_singleton, Subgroup.coe_inv]; ring
  obtain ⟨M, i1, i2, ρ, ω, s, s0', r0, rm, rv, rs, rn, rf, rx⟩ := exists_model (G := U × U) A c
    (by intro x y z; rw [hc, hc, hc, ← AddChar.map_add_eq_mul]; congr 1; simp only [Matrix.add_apply, map_add]; ring)
    (by intro x y z; rw [hc, hc, hc, ← AddChar.map_add_eq_mul]; congr 1; simp only [Matrix.add_apply, map_add]; ring)
    (by intro x; rw [hc]; simp [mul_comm])
    (by intro x; rw [hc]; simp)
    (by
      intro u hu w hw
      rw [hc]; apply hψ1
      rw [hmem, map_div₀, h2, div_one, map_mul, hx0, one_mul]
      rw [hAm] at hu hw
      refine (Valuation.map_sub_le _ ?_ ?_)
      · rw [map_mul, hv]; exact mul_le_one' hw hu
      · rw [map_mul, hv]; exact mul_le_one' hw hu)
    (by
      intro z hz
      rw [hAm, not_le] at hz
      have hz0 : z 0 0 ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
      have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0] at hϖ; simp at hϖ
      refine ⟨Matrix.of fun _ _ => σ (ϖ⁻¹ / (2 * δ * z 0 0)), ?_, ?_⟩
      · rw [hAm, Matrix.of_apply, hv, map_div₀, hϖi, map_mul, map_mul, h2, hx0, one_mul, one_mul]
        have hne : Valued.v (z 0 0) ≠ 0 := (zero_lt_one.trans hz).ne'
        rw [div_le_one₀ (zero_lt_one.trans hz)]
        rw [← WithZero.exp_log hne] at hz ⊢
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hz
        rw [WithZero.exp_le_exp]; omega
      · rw [hc, ← AddChar.map_add_eq_mul]
        have hσz : σ (z 0 0) ≠ 0 := (map_ne_zero σ).2 hz0
        convert hψ2 using 2
        have e : σ (ϖ⁻¹ / (2 * δ * z 0 0)) = ϖ⁻¹ / (2 * -δ * σ (z 0 0)) := by
          rw [map_div₀, map_inv₀, hϖσ, map_mul, map_mul, hσδ, map_ofNat]
        rw [Matrix.of_apply, hσ, e]
        field_simp
        ring)
    a (by intro x; simp [a]) (by
      intro g k x
      obtain ⟨t1, -, -, h1⟩ := ha0 g x
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [a, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, mul_inv_rev, Units.val_mul, Matrix.mul_assoc])
    (by intro g x y; simp only [a, Matrix.mul_add, Matrix.add_mul])
    (by
      intro g x y
      obtain ⟨t, t1, -, h1⟩ := ha0 g x
      rw [hc, hc, h1, h1]; congr 2
      simp only [map_mul]
      linear_combination δ * (σ (y 0 0) * x 0 0 - y 0 0 * σ (x 0 0)) * t1)
    (by
      intro g x
      obtain ⟨t, -, t2, h1⟩ := ha0 g x
      rw [hAm, hAm, h1, map_mul, t2, one_mul])
  have hs : LocVac ρ s := fun u hu => rv u ((hAm' u).1 hu)
  refine ⟨δ, ψ, M, i1, i2, ρ, ω, s, ⟨h, hq, one_mem _, one_mem _, ?_, ?_, ⟨hx0, hσδ⟩, fun a ha _ => hψ1 a ha,
    ⟨1, one_mem _, map_one σ, by simpa using hψ2⟩, r0, rm, ?_, fun g k x => rn (g, k) x, ?_⟩, s0', hs, rs, ⟨fun _ _ => ϖ⁻¹, rx _ hϖn⟩⟩
  · intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  · intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  · rw [eq_top_iff, ← rs]
    apply Submodule.span_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, s, hs, rfl⟩
  · intro g k _ _ t ht
    exact rf (g, k) t fun u hu => ht u ((hAm' u).2 hu)
end GlobalTheory.Hk3.LatModel

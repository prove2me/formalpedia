-- Prove2me | solution 1 for GlobalTheory.HolRead.baseDict_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:30:02.732576+00:00
-- url     : https://prove2.me/submissions/d5662a87-4899-4aac-a570-adcff50e15e2

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_51.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOfCountableCommutatorsUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDictionaryExistsGoodEmbedding
import Theorems.hex_75.hex_ef.Thm_P2M_GlobalTheory_HolRead_archM_mul__3a593393ad97
import Theorems.hex_3a.hex_e4.Thm_GlobalTheory_HolRead_archM_det_unit
import Theorems.hex_fc.hex_b6.Thm_GlobalTheory_HolRead_archM_rational
import Theorems.hex_bc.hex_db.Thm_GlobalTheory_HolRead_exp_unitary_of_lie
import Theorems.hex_31.hex_bc.Thm_GlobalTheory_HolRead_negFirst_of_orth
import Theorems.hex_7b.hex_d8.Thm_GlobalTheory_HolRead_NegFirst_det_unit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_72.hex_f5.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_herm
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_unit
import Theorems.hex_fd.hex_82.Thm_GlobalTheory_SmoothForms_RealPts_infEmb_unique
import Theorems.hex_38.hex_25.Thm_GlobalTheory_central_of_countable_commutators_unitary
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
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead
variable {D : D7}
namespace GlobalTheory.HolRead
theorem _root_.solution (V : HSp D) {r : ℕ} (hr : V.rank = r) {Comp : Type} (X : Comp → Data D.host.E r)
    (dict : GA D V → Σ k, Frame (X k).Ψ r) (Kf : Subgroup (GA D V))
    (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (hθ : IsInfFam θ)
    (th th' : ∀ k, (X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (hth : ∀ k τ, IsInfEmb τ.1 (th k τ)) (hth' : ∀ k τ, IsInfEmb τ.1 (th' k τ))
    (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (hΨ : ∀ k τ, τ ∈ (X k).Ψ ↔ ∃ ρ, τ = tauE D ρ) (hW : ∀ k, ModelW V hr (X k)) (hO : ∀ k, IsOrthogonalFrame (X k) x₀)
    (hD : DictIsUnif V dict Kf th hr)
    (hL : ∀ h, ∃ γ ∈ GQ V, ∀ τ : (X (dict h).1).Ψ, mat (dict h).2 τ =
      Matrix.reindex (finCongr hr) (finCongr hr) (archM V (th' (dict h).1 τ) (γ * h)) * x₀ τ.1) :
    ∃ x, BaseDict θ V hr X dict Kf x := by
  subst hr
  have hre : ∀ M : Matrix (Fin V.rank) (Fin V.rank) ℂ,
      Matrix.reindex (finCongr (rfl : V.rank = V.rank)) (finCongr rfl) M = M := fun M => rfl
  obtain ⟨-, -, ⟨x0, hx0, hmul⟩, -, -, hfib⟩ := hD
  have e1 : ∀ k (τ : (X k).Ψ) ρ, τ.1 = tauE D ρ → th k τ = θ ρ := fun k τ ρ e =>
    GlobalTheory.SmoothForms.RealPts.infEmb_unique τ.1 _ _ (hth k τ) (e ▸ hθ ρ)
  have e2 : ∀ k (τ : (X k).Ψ) ρ, τ.1 = tauE D ρ → th' k τ = θ ρ := fun k τ ρ e =>
    GlobalTheory.SmoothForms.RealPts.infEmb_unique τ.1 _ _ (hth' k τ) (e ▸ hθ ρ)
  have hN : ∀ k, NegFirst V (X k).p0 fun ρ => x₀ (tauE D ρ) := fun k =>
    negFirst_of_orth V (X k) (hW k) (fun ρ => (hΨ k _).2 ⟨ρ, rfl⟩) x₀ (hO k)
  have hL' : ∀ h k (y : Frame (X k).Ψ V.rank), dict h = ⟨k, y⟩ → ∃ γ ∈ GQ V, ∀ ρ (τ : (X k).Ψ), τ.1 = tauE D ρ →
      mat y τ = archM V (θ ρ) (γ * h) * x₀ (tauE D ρ) := by
    intro h k y e
    have := hL h
    rw [e] at this
    obtain ⟨γ, hγ, H⟩ := this
    refine ⟨γ, hγ, fun ρ τ eτ => ?_⟩
    have := H τ
    rw [hre, e2 k τ ρ eτ, eτ] at this
    exact this
  have hmul' : ∀ g k (y : Frame (X k).Ψ V.rank), dict g = ⟨k, y⟩ → ∀ u ∈ GinfC V, ∃ γ' ∈ (X k).Γ,
      dict (g * u) = ⟨k, lact γ' (rmul y (archMat V th rfl x0 u k))⟩ := by
    intro g k y e u hu
    have := hmul g u hu
    rw [e] at this
    exact this
  have hA : ∀ k (τ : (X k).Ψ) ρ, τ.1 = tauE D ρ → ∀ u, mat (archMat V th rfl x0 u k) τ =
      (mat (x0 k) τ)⁻¹ * archM V (θ ρ) u * mat (x0 k) τ := by
    intro k τ ρ e u
    rw [← e1 k τ ρ e]
    rfl
  have hcen : ∀ k (τ : (X k).Ψ) ρ, τ.1 = tauE D ρ → ∀ u, mat (archMat V th rfl x0 u k) τ =
      (x₀ (tauE D ρ))⁻¹ * archM V (θ ρ) u * x₀ (tauE D ρ) := by
    intro k τ ρ e
    obtain ⟨g0, hg0⟩ := (hx0 k).2
    obtain ⟨γ0, hγ0, H0⟩ := hL' g0 k _ hg0
    have H0' := H0 ρ τ e
    set a := archM V (θ ρ) (γ0 * g0) with ha
    set x := x₀ (tauE D ρ) with hx
    have hxu : IsUnit x.det := (hN k).det_unit ρ
    have hau : IsUnit a.det := archM_det_unit _ _ _
    have haxu : IsUnit (a * x).det := by rw [Matrix.det_mul]; exact hau.mul hxu
    haveI : Countable D.host.E := (Module.finBasis ℚ D.host.E).equivFun.injective.countable
    haveI : Countable (Matrix (Fin V.rank) (Fin V.rank) D.host.E) :=
      inferInstanceAs (Countable (Fin V.rank → Fin V.rank → D.host.E))
    have hc : ∀ w, w * a = a * w := by
      refine GlobalTheory.central_of_countable_commutators_unitary V.rank (gramAt D V ρ) a
        (Set.range fun M : Matrix (Fin V.rank) (Fin V.rank) D.host.E => M.map (tauE D ρ))
        (GlobalTheory.SmoothForms.RealPts.gramAt_herm V ρ) (GlobalTheory.SmoothForms.RealPts.gramAt_unit V ρ) hau
        (Set.countable_range _) fun Z hZ t => ?_
      have hZ' : Zᴴ * gramAt D V ρ + gramAt D V ρ * Z = 0 := hZ
      have hU : NormedSpace.exp (t • Z) ∈ Formalism.QuantumDeterminants.UH (gramAt D V ρ) := by
        refine exp_unitary_of_lie (GlobalTheory.SmoothForms.RealPts.gramAt_unit V ρ) ?_
        rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hZ', smul_zero]
      obtain ⟨u, hu, huU⟩ := (GlobalTheory.SmoothForms.RealPts.glue θ hθ V).2
        (fun ρ' => if ρ' = ρ then NormedSpace.exp (t • Z) else 1) (fun ρ' => by
          by_cases h : ρ' = ρ
          · subst h; simpa using hU
          · simp [h, Formalism.QuantumDeterminants.UH])
      have hUu : archM V (θ ρ) u = NormedSpace.exp (t • Z) := by
        have := huU ρ
        rw [if_pos rfl] at this
        exact this
      have hinv : NormedSpace.exp (t • Z) * NormedSpace.exp (-(t • Z)) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • Z)).neg_right]
        simp
      generalize NormedSpace.exp (t • Z) = U at hUu hinv
      generalize NormedSpace.exp (-(t • Z)) = U' at hinv
      obtain ⟨γ', -, h1⟩ := hmul' g0 k _ hg0 u hu
      obtain ⟨γ'', hγ'', h2⟩ := hL' _ k _ h1
      have h3 := h2 ρ τ e
      obtain ⟨δ, hδ⟩ := archM_rational V (γ'' * γ0⁻¹) (mul_mem hγ'' (inv_mem hγ0))
      have h4 : γ'' * (g0 * u) = (γ'' * γ0⁻¹) * (γ0 * g0) * u := by group
      rw [h4, archM_mul', archM_mul', hδ _ _ (hθ ρ), ← ha, hUu] at h3
      change γ'.1.map τ.1 * (mat (x0 k) τ * mat (archMat V th rfl x0 u k) τ) = _ at h3
      rw [hA k τ ρ e, H0', hUu, e, ← Matrix.mul_assoc (a * x), ← Matrix.mul_assoc (a * x),
        Matrix.mul_nonsing_inv _ haxu, Matrix.one_mul, ← hx] at h3
      have h5 : γ'.1.map (tauE D ρ) * (U * a) = δ.1.map (tauE D ρ) * a * U := by
        have := congrArg (· * x⁻¹) h3
        simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hxu, Matrix.mul_one] using this
      refine ⟨(γ'⁻¹).1 * δ.1, ?_⟩
      have h6 : (γ'⁻¹).1.map (tauE D ρ) * γ'.1.map (tauE D ρ) = 1 := by
        rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      show ((γ'⁻¹).1 * δ.1).map (tauE D ρ) = _
      rw [Matrix.map_mul, ← Matrix.one_mul (U * a), ← h6, Matrix.mul_assoc _ _ (U * a), h5]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hinv, Matrix.one_mul, Matrix.mul_nonsing_inv _ hau, Matrix.mul_one]
    intro u
    rw [hA k τ ρ e, H0', Matrix.mul_inv_rev, Matrix.mul_assoc x⁻¹, Matrix.mul_assoc x⁻¹, Matrix.mul_assoc x⁻¹,
      Matrix.mul_assoc a⁻¹, ← Matrix.mul_assoc _ a, hc, Matrix.mul_assoc a, ← Matrix.mul_assoc a⁻¹,
      Matrix.nonsing_inv_mul _ hau, Matrix.one_mul]
  refine ⟨fun ρ => x₀ (tauE D ρ), fun k => ⟨⟨hΨ k, hW k⟩, hN k, ?_⟩, fun h => ?_, hfib⟩
  · obtain ⟨g, hg⟩ := (hx0 k).2
    exact ⟨g, by rw [hg]⟩
  · obtain ⟨γ, hγ, H⟩ := hL' h (dict h).1 (dict h).2 rfl
    refine ⟨γ, hγ, fun ρ τ e => H ρ τ e, fun u hu => ?_⟩
    obtain ⟨γ', hγ', h1⟩ := hmul h u hu
    refine ⟨γ', hγ', _, h1, fun ρ τ e => ?_⟩
    change mat (dict h).2 τ * mat (archMat V th rfl x0 u (dict h).1) τ =
      archM V (θ ρ) (γ * h * u) * x₀ (tauE D ρ)
    rw [hcen _ τ ρ e, H ρ τ e, archM_mul' V _ (γ * h) u]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (x₀ _), Matrix.mul_nonsing_inv _ ((hN (dict h).1).det_unit ρ), Matrix.one_mul]
end GlobalTheory.HolRead

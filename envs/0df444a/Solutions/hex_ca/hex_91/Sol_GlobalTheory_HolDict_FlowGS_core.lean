-- Prove2me | solution 1 for GlobalTheory.HolDict.FlowGS.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:29:00.647354+00:00
-- url     : https://prove2.me/submissions/85986161-ed14-4644-8185-022d2c08cc01

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_5a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialNonneg
import Theorems.hex_dd.hex_44.Thm_GlobalTheory_HolDict_FlowGS_tri_gram
import Theorems.hex_2c.hex_28.Thm_GlobalTheory_HolDict_FlowGS_tri_vec
import Theorems.hex_eb.hex_70.Thm_GlobalTheory_HolDict_FlowGS_partial_nonneg
import Theorems.hex_c3.hex_ca.Thm_GlobalTheory_HolDict_FlowGS_partial_le
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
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


section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.FlowGS
private theorem tri_eq_zero_of_gt (E : ℕ → ℝ) (Y : ℕ → ℂ) (τ : ℝ) (ρ : ℕ → ℝ) {a j : ℕ} (h : j < a) :
    tri E Y τ ρ a j = 0 := by
  unfold tri; rw [if_pos h]
private theorem tri_self (E : ℕ → ℝ) (Y : ℕ → ℂ) (τ : ℝ) (ρ : ℕ → ℝ) (a : ℕ) :
    tri E Y τ ρ a a = (ρ (a + 1) : ℂ) / ρ a := by
  unfold tri; rw [if_neg (lt_irrefl a), if_pos rfl]
end GlobalTheory.HolDict.FlowGS
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.FlowGS
namespace GlobalTheory.HolDict.FlowGS
theorem _root_.solution (n q : ℕ) (y : Fin n → ℂ) (hy : star y ⬝ᵥ (sgnM n q).mulVec y = 0) (t : ℝ) (ht : 0 ≤ t) :
    ∃ b : Mt n, UpT b ∧
      bᴴ * sgnM n q * b = sgnM n q + ((2 * t : ℝ) : ℂ) • vecMulVec ((sgnM n q).mulVec y) (star y ᵥ* sgnM n q) ∧
      (∀ a, ‖b a a‖ ≤ (1 + 2 * ∑ c, ‖y c‖ ^ 2) * (1 + t) ∧ ‖b a a‖⁻¹ ≤ (1 + 2 * ∑ c, ‖y c‖ ^ 2) * (1 + t)) ∧
      ∀ a, ‖(b.mulVec y) a‖ ^ 2 * (1 + t) ≤ ‖y a‖ ^ 2 + 1 := by
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → ℂ, ∀ c, Y c = if h : c < n then y ⟨c, h⟩ else 0 := ⟨_, fun _ => rfl⟩
  have hY : ∀ i : Fin n, Y i = y i := fun i => by rw [hYd, dif_pos i.isLt]
  have hYz : ∀ c, n ≤ c → Y c = 0 := fun c hc => by rw [hYd, dif_neg (show ¬ c < n by omega)]
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → ℝ, ∀ c, g c = ‖Y c‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hgnn : ∀ c, 0 ≤ g c := fun c => by rw [hgd]; positivity
  have hgz : ∀ c, n ≤ c → g c = 0 := fun c hc => by rw [hgd, hYz c hc]; simp
  have hPn : ∑ c ∈ Finset.range n, ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c = 0 := by
    have h1 : ((∑ c ∈ Finset.range n, ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c : ℝ) : ℂ) =
        star y ⬝ᵥ (sgnM n q).mulVec y := by
      rw [Finset.sum_range]
      simp only [hgd, hY, dotProduct, sgnM, Matrix.mulVec_diagonal, Pi.star_apply]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      have := Complex.conj_mul' (y i)
      rw [Complex.star_def]
      linear_combination (-((ReciprocityTheory.ChartRestriction.G.FD.sgn q i : ℝ) : ℂ)) * this
    have h2 := h1.trans hy
    exact_mod_cast h2
  have hPnn : ∀ k, 0 ≤ ∑ c ∈ Finset.range k, ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c :=
    fun k => partial_nonneg q n g hgnn hgz hPn k
  have hPle : ∀ k, ∑ c ∈ Finset.range k, ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c ≤ ∑ c ∈ Finset.range n, g c :=
    fun k => partial_le q n g hgnn hgz k
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℕ → ℝ, ∀ k,
      ρ k = Real.sqrt (1 + 2 * t * ∑ c ∈ Finset.range k, ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c) := ⟨_, fun _ => rfl⟩
  have hρsq : ∀ k, ρ k ^ 2 = 1 + 2 * t * ∑ c ∈ Finset.range k, ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c := fun k => by
    rw [hρd, Real.sq_sqrt]; nlinarith [hPnn k, mul_nonneg ht (hPnn k)]
  have hρnn : ∀ k, 0 ≤ ρ k := fun k => by rw [hρd]; exact Real.sqrt_nonneg _
  have hρ1 : ∀ k, 1 ≤ ρ k := fun k => by nlinarith [hρsq k, hρnn k, hPnn k, mul_nonneg ht (hPnn k)]
  have hρ0 : ∀ k, ρ k ≠ 0 := fun k => (lt_of_lt_of_le one_pos (hρ1 k)).ne'
  have h0 : ρ 0 = 1 := by rw [hρd]; simp
  have hE : ∀ a, ReciprocityTheory.ChartRestriction.G.FD.sgn q a * ReciprocityTheory.ChartRestriction.G.FD.sgn q a = 1 := fun a => by
    unfold ReciprocityTheory.ChartRestriction.G.FD.sgn; split_ifs <;> norm_num
  have hs : ∀ a, (ρ (a + 1) : ℂ) ^ 2 = (ρ a : ℂ) ^ 2 +
      ((2 * t : ℝ) : ℂ) * ((ReciprocityTheory.ChartRestriction.G.FD.sgn q a : ℝ) : ℂ) * (Y a * star (Y a)) := by
    intro a
    have hr : ρ (a + 1) ^ 2 = ρ a ^ 2 + 2 * t * ReciprocityTheory.ChartRestriction.G.FD.sgn q a * ‖Y a‖ ^ 2 := by
      rw [hρsq, hρsq, Finset.sum_range_succ, hgd]; ring
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
    rw [Complex.star_def, Complex.mul_conj']
    push_cast at hc ⊢
    linear_combination hc
  have hlow : ∀ a c : Fin n, c < a → tri (ReciprocityTheory.ChartRestriction.G.FD.sgn q) Y (2 * t) ρ a c = 0 :=
    fun a c h => tri_eq_zero_of_gt _ _ _ _ (Fin.lt_iff_val_lt_val.mp h)
  refine ⟨Matrix.of fun a j : Fin n => tri (ReciprocityTheory.ChartRestriction.G.FD.sgn q) Y (2 * t) ρ a j, ?_, ?_, ?_, ?_⟩
  · unfold UpT
    refine ⟨?_, fun a c h => by simpa using hlow a c h⟩
    have hUT : (Matrix.of fun a j : Fin n => tri (ReciprocityTheory.ChartRestriction.G.FD.sgn q) Y (2 * t) ρ a j).IsUpperTriangular :=
      fun i j h => by simpa using hlow i j h
    rw [Matrix.det_of_isUpperTriangular hUT, Finset.prod_ne_zero_iff]
    intro a _
    simp only [Matrix.of_apply]
    rw [tri_self]
    exact div_ne_zero (by exact_mod_cast hρ0 _) (by exact_mod_cast hρ0 _)
  · ext i j
    have key := tri_gram (ReciprocityTheory.ChartRestriction.G.FD.sgn q) Y (2 * t) ρ hE hρ0 h0 hs i j n
    rw [if_neg (show ¬ (n ≤ (i : ℕ) ∧ n ≤ (j : ℕ)) from fun h => by have := i.isLt; omega),
      Finset.sum_range] at key
    simp only [hY] at key
    rw [Matrix.mul_apply]
    simp only [sgnM, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal,
      Matrix.vecMul_diagonal, Pi.star_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [eq_self_iff_true, if_true] at key ⊢
      linear_combination key
    · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [hij, hij', if_false] at key ⊢
      linear_combination key
  · have hG : ∑ c, ‖y c‖ ^ 2 = ∑ c ∈ Finset.range n, g c := by
      rw [Finset.sum_range]; simp only [hgd, hY]
    have hGnn : 0 ≤ ∑ c ∈ Finset.range n, g c := Finset.sum_nonneg fun c _ => hgnn c
    have hρle : ∀ k, ρ k ≤ 1 + 2 * t * ∑ c ∈ Finset.range n, g c := fun k => by
      nlinarith [hρsq k, hρ1 k, hPle k, mul_le_mul_of_nonneg_left (hPle k) ht]
    have hM : 1 + 2 * t * ∑ c ∈ Finset.range n, g c ≤ (1 + 2 * ∑ c ∈ Finset.range n, g c) * (1 + t) := by
      nlinarith [mul_nonneg ht hGnn]
    intro a
    simp only [Matrix.of_apply]
    rw [tri_self, hG, ← Complex.ofReal_div, Complex.norm_of_nonneg (div_nonneg (hρnn _) (hρnn _)), inv_div]
    constructor
    · calc ρ ((a : ℕ) + 1) / ρ a ≤ ρ ((a : ℕ) + 1) := div_le_self (hρnn _) (hρ1 _)
        _ ≤ _ := (hρle _).trans hM
    · calc ρ a / ρ ((a : ℕ) + 1) ≤ ρ a := div_le_self (hρnn _) (hρ1 _)
        _ ≤ _ := (hρle _).trans hM
  · intro a
    have key := tri_vec (ReciprocityTheory.ChartRestriction.G.FD.sgn q) Y (2 * t) ρ hρ0 hs a n
    rw [if_neg (show ¬ (n ≤ (a : ℕ)) from by have := a.isLt; omega), Finset.sum_range] at key
    simp only [hY] at key
    have hρn : (ρ n : ℂ) ^ 2 = 1 := by
      have : ρ n ^ 2 = 1 := by rw [hρsq, hPn]; ring
      exact_mod_cast this
    rw [hρn, mul_one] at key
    have hv : (Matrix.of fun a j : Fin n => tri (ReciprocityTheory.ChartRestriction.G.FD.sgn q) Y (2 * t) ρ a j).mulVec y a =
        y a / ((ρ a * ρ ((a : ℕ) + 1) : ℝ) : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [key, Complex.ofReal_mul]
    have hsg : ReciprocityTheory.ChartRestriction.G.FD.sgn q a = 1 ∨ ReciprocityTheory.ChartRestriction.G.FD.sgn q a = -1 := by
      unfold ReciprocityTheory.ChartRestriction.G.FD.sgn; split_ifs <;> simp
    have hPs : ∑ c ∈ Finset.range ((a : ℕ) + 1), ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c =
        ∑ c ∈ Finset.range (a : ℕ), ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c + ReciprocityTheory.ChartRestriction.G.FD.sgn q a * ‖y a‖ ^ 2 := by
      rw [Finset.sum_range_succ, hgd, hY]
    have hA := hPnn a
    have hB := hPnn ((a : ℕ) + 1)
    have hz : 0 ≤ ‖y a‖ ^ 2 := by positivity
    have hAB : 1 + 2 * t * ‖y a‖ ^ 2 ≤
        (1 + 2 * t * ∑ c ∈ Finset.range (a : ℕ), ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c) *
          (1 + 2 * t * ∑ c ∈ Finset.range ((a : ℕ) + 1), ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c) := by
      rw [hPs] at hB ⊢
      rcases hsg with h | h
      · rw [h] at hB ⊢
        nlinarith [mul_nonneg ht hA, mul_nonneg ht hz, sq_nonneg (t * ∑ c ∈ Finset.range (a : ℕ), ReciprocityTheory.ChartRestriction.G.FD.sgn q c * g c),
          mul_nonneg (mul_nonneg ht hA) (mul_nonneg ht hz)]
      · rw [h] at hB ⊢
        nlinarith [mul_nonneg ht hB, mul_nonneg ht hz, mul_nonneg (mul_nonneg ht hB) (mul_nonneg ht hB),
          mul_nonneg (mul_nonneg ht hz) (mul_nonneg ht hB), mul_nonneg ht hA]
    rw [hv, norm_div, Complex.norm_of_nonneg (mul_nonneg (hρnn _) (hρnn _)), div_pow, mul_pow, hρsq, hρsq,
      div_mul_eq_mul_div, div_le_iff₀ (by nlinarith [mul_nonneg ht hA, mul_nonneg ht hB, mul_nonneg (mul_nonneg ht hA) (mul_nonneg ht hB)])]
    nlinarith [hAB, mul_le_mul_of_nonneg_left hAB (by positivity : (0 : ℝ) ≤ ‖y a‖ ^ 2 + 1), mul_nonneg ht hz,
      mul_nonneg (mul_nonneg ht hz) hz]
end GlobalTheory.HolDict.FlowGS

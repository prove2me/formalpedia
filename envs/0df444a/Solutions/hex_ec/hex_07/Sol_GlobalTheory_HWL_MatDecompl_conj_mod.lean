-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.conj_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:09:17.556729+00:00
-- url     : https://prove2.me/submissions/b0d513e1-a9c9-42a1-808b-da99f6a71036

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_HWL_MatDecompl_NearM_sub
import Theorems.hex_8c.hex_e0.Thm_GlobalTheory_HWL_MatDecompl_NearM_add
import Theorems.hex_dc.hex_ec.Thm_GlobalTheory_HWL_MatDecompl_NearM_neg
import Theorems.hex_c9.hex_eb.Thm_GlobalTheory_HWL_MatDecompl_NearM_of_smul
import Theorems.hex_f7.hex_b1.Thm_GlobalTheory_HWL_MatDecompl_NearM_mono
import Theorems.hex_8e.hex_29.Thm_GlobalTheory_HWL_MatDecompl_NearM_cancel
import Theorems.hex_46.hex_15.Thm_GlobalTheory_HWL_MatDecompl_NearM_mul
import Theorems.hex_97.hex_fd.Thm_GlobalTheory_HWL_MatDecompl_NearM_smul
import Theorems.hex_db.hex_2a.Thm_GlobalTheory_HWL_MatDecompl_NearM_one
import Theorems.hex_90.hex_86.Thm_GlobalTheory_HWL_MatDecompl_contract
import Theorems.hex_11.hex_36.Thm_GlobalTheory_HWL_MatDecompl_opT_apply
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_HWL_MatDecompl_near_opT
import Theorems.hex_b8.hex_e6.Thm_GlobalTheory_HWL_MatDecompl_opT_mem
import Theorems.hex_0a.hex_bd.Thm_GlobalTheory_HWL_MatDecompl_isUnit_of_mul_eq
import Theorems.hex_74.hex_02.Thm_GlobalTheory_HWL_MatDecompl_exists_of_mem_modSub
import Theorems.hex_ae.hex_a8.Thm_GlobalTheory_HWL_MatDecompl_exists_approx
import Theorems.hex_08.hex_15.Thm_GlobalTheory_HWL_MatDecompl_Conj_trans
import Theorems.hex_68.hex_e8.Thm_GlobalTheory_HWL_MatDecompl_conj_pow
import Theorems.hex_ff.hex_ba.Thm_GlobalTheory_HWL_MatDecompl_near_pow
import Theorems.hex_05.hex_35.Thm_GlobalTheory_HWL_MatDecompl_pole_pow
import Theorems.hex_39.hex_77.Thm_P2M_GlobalTheory_HWL_MatDecompl_exists_pole__7509d2a06ad1
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_81.hex_20.Thm_GlobalTheory_Decompl_Near_cancel
import Theorems.hex_a5.hex_e0.Thm_GlobalTheory_Decompl_Near_mono
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_c9.hex_37.Thm_GlobalTheory_Decompl_Near_neg
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_Decompl_Near_sub
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
variable {τ : A} (hτ : ι τ = t) (ht : IsUnit t) (hp : 2 ≤ p) {φ : R →+* R}
  (h3 : ∀ m x, Near ι p t m x → Near ι p t (p * m) (φ x)) {S : Subring R}
  (meet : ∀ x, (∀ m, Near ι p t m x) → ∃ r, x = (p : R) * r)
  (comp : ∀ (k : ℕ) (f : ℕ → R), (∀ i, f i ∈ S) → (∀ i, Near ι p t (i + k) (f i)) →
    ∃ x ∈ S, ∀ m, Near ι p t (m + k) (x - ∑ i ∈ Finset.range m, f i))
  (hφS : ∀ x ∈ S, φ x ∈ S) {io : E →+* R} (hioS : ∀ e, io e ∈ S)
  (hD : ∀ x ∈ modSub io p, φ x ∈ modSub io p)
  (hpole : ∀ x, ∃ k, Near ι p t 0 (t ^ k * x))
  (h2 : ∀ x ∈ S, ∀ m, ∃ u ∈ perfSub φ (modSub io p) hD, Near ι p t m (x - u))
include hτ ht hp h3 meet comp hφS hioS hpole h2
namespace GlobalTheory.HWL.MatDecompl
theorem _root_.solution (hφt : (p : R) ∣ t ^ p - φ t) (hJ : ∀ x : R, IsUnit (1 + (p : R) * x))
    (hinv : ∀ X Y : Matrix n n R, X ∈ matS S → X * Y = 1 → Y ∈ matS S)
    (F : Matrix n n R) (hF : F ∈ matS S) (hu : IsUnit F) :
    ∃ F' ∈ matS S, IsUnit F' ∧ Conj φ S F F' ∧
      ∃ (e : Matrix n n E) (r : Matrix n n R), F' = io.mapMatrix e + (p : R) • r := by
  obtain ⟨G, hG⟩ := hu.exists_right_inv
  have hGS := hinv F G hF hG
  obtain ⟨K, hKF, hKG⟩ := exists_pole₂ hτ hpole F G
  obtain ⟨N, u, hN, hu'⟩ := exists_approx (X := F) fun i j => h2 _ (hF i j) (3 * K + 1)
  obtain ⟨e, r, her⟩ := exists_of_mem_modSub (X := (φ ^ N).mapMatrix u) hN
  have hδ : NearM ι p t (p ^ N * (3 * K + 1)) ((φ ^ N).mapMatrix F - io.mapMatrix e) := by
    have h : NearM ι p t (p ^ N * (3 * K + 1)) ((φ ^ N).mapMatrix (F - u)) :=
      fun i j => near_pow h3 N _ _ (hu' i j)
    have := h.add (NearM.of_smul _ r)
    rw [map_sub, her] at this
    convert this using 1
    abel
  have hF1 : NearM ι p t 0 (t ^ (p ^ N * K) • (φ ^ N).mapMatrix F) :=
    fun i j => pole_pow h3 hφt N K _ (hKF i j)
  have hG1 : NearM ι p t 0 (t ^ (p ^ N * K) • (φ ^ N).mapMatrix G) :=
    fun i j => pole_pow h3 hφt N K _ (hKG i j)
  have hF1S : (φ ^ N).mapMatrix F ∈ matS S :=
    fun i j => pow_mem_of_le hφS (Nat.zero_le N) (hF i j)
  have hG1S : (φ ^ N).mapMatrix G ∈ matS S :=
    fun i j => pow_mem_of_le hφS (Nat.zero_le N) (hGS i j)
  have hGF : (φ ^ N).mapMatrix G * (φ ^ N).mapMatrix F = 1 := by
    rw [← map_mul, mul_eq_one_comm.1 hG, map_one]
  have hc := conj_pow hφS hF hu N
  have hu1 := hu.map (φ ^ N).mapMatrix
  have hBS : io.mapMatrix e ∈ matS S := fun i j => hioS _
  generalize (φ ^ N).mapMatrix F = F₁ at *
  generalize (φ ^ N).mapMatrix G = G₁ at *
  have hB : NearM ι p t 0 (t ^ (p ^ N * K) • io.mapMatrix e) := by
    have := hF1.sub ((hδ.mono hτ (Nat.zero_le _)).smul hτ (p ^ N * K))
    rwa [← smul_sub, sub_sub_cancel] at this
  have hy : NearM ι p t (2 * (p ^ N * K) + 1) (-((F₁ - io.mapMatrix e) * G₁)) := by
    refine NearM.neg (NearM.cancel ht (k := p ^ N * K) ?_)
    rw [← mul_smul_comm]
    have : 0 < p ^ N := pow_pos (by omega) N
    exact (hδ.mul hG1).mono hτ (by nlinarith)
  obtain ⟨z, hzS, hz, r₁, hr₁⟩ := contract hτ meet comp _ _ (near_opT hτ ht hp h3 hB hG1)
    (opT_mem hφS hBS hG1S) _ (neg_mem (mul_mem (sub_mem hF1S hBS) hG1S)) hy
  obtain ⟨W, -, -, r₂, hr₂⟩ := contract hτ meet comp (AddMonoidHom.mulLeft (-z)) 0
    (fun k X hX => (hz.neg.mul hX).mono hτ (by omega))
    (fun X hX => mul_mem (neg_mem hzS) hX) 1 (one_mem _) NearM.one
  have hU : IsUnit (1 + z) := isUnit_of_mul_eq hJ (Y := W) (r := r₂) (by
    rw [AddMonoidHom.coe_mulLeft, neg_mul] at hr₂
    rw [add_mul, one_mul]
    linear_combination (norm := abel) hr₂)
  obtain ⟨V, hV⟩ := hU.exists_right_inv
  have hVU := mul_eq_one_comm.1 hV
  have hUS : 1 + z ∈ matS S := add_mem (one_mem _) hzS
  have hVS := hinv _ _ hUS hV
  have hVu : IsUnit V := isUnit_iff_exists.2 ⟨_, hVU, hV⟩
  have key : (1 + z) * F₁ = io.mapMatrix e * φ.mapMatrix (1 + z) + (p : R) • (r₁ * F₁) := by
    have := congrArg (· * F₁) hr₁
    simp only [add_mul, neg_mul, opT_apply, mul_assoc, hGF, mul_one, smul_mul_assoc] at this
    rw [map_add, map_one, mul_add, mul_one, add_mul, one_mul, this]
    abel
  refine ⟨(1 + z) * F₁ * φ.mapMatrix V, mul_mem (mul_mem hUS hF1S)
    (show φ.mapMatrix V ∈ matS S from fun i j => hφS _ (hVS i j)),
    (hU.mul hu1).mul (hVu.map _), hc.trans ⟨V, hVS, hVu, ?_⟩, e, r₁ * F₁ * φ.mapMatrix V, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hVU, one_mul]
  · rw [key, add_mul, mul_assoc (io.mapMatrix e), ← map_mul, hV, map_one, mul_one, smul_mul_assoc]
end GlobalTheory.HWL.MatDecompl

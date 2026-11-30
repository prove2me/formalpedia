-- Prove2me | solution 1 for GlobalTheory.Mem.An.ExplUsed.explicit_formula_used
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:07:35.998327+00:00
-- url     : https://prove2.me/submissions/7fe5a7cb-0aa1-445e-bcc1-2e57156e8d28

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_ef.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrderStatement
import Definitions.hex_fe.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetryStatement
import Definitions.hex_a5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0TruncatedExplicitFormula
import Theorems.hex_7b.hex_84.Thm_GlobalTheory_Mem_An_ExplUsed_zsumR_inv_norm_nonneg
import Theorems.hex_aa.hex_a2.Thm_GlobalTheory_Mem_An_ExplUsed_zsum_inv_eq
import Theorems.hex_96.hex_23.Thm_GlobalTheory_Mem_An_ExplUsed_norm_zsum_inv_le
import Theorems.hex_a5.hex_97.Thm_GlobalTheory_Mem_An_ExplUsed_log_two_pi_bounds
import Theorems.hex_d6.hex_07.Thm_GlobalTheory_Mem_An_ExplUsed_half_le_log
import Theorems.hex_3a.hex_58.Thm_GlobalTheory_Mem_An_ExplUsed_zeta_const_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.ExplUsed
namespace GlobalTheory.Mem.An.ExplUsed
theorem _root_.solution : GlobalTheory.Mem.An.ExplZeta → GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ u T : ℝ, 2 ≤ T → T ≤ u → ‖GlobalTheoryTheory.psi0 χ u + zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤ C * (u * Real.log (q * u * T) ^ 2 / T + Real.log (q * u) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ⟨C₃, h₃⟩
  refine ⟨|C₁| + |C₂| + 4 * |C₃| + 20, fun q _ χ hχ u T hT hTu => ?_⟩
  have hu : 2 ≤ u := hT.trans hTu
  have hL := half_le_log hu
  have hS := zsumR_inv_norm_nonneg χ
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hqu : Real.log (q * u) = Real.log q + Real.log u :=
    Real.log_mul (by positivity) (by positivity)
  have hE : u * Real.log (q * u * T) ^ 2 / T = u / T * Real.log (q * u * T) ^ 2 := by ring
  have hE0 : 0 ≤ u / T * Real.log (q * u * T) ^ 2 := by positivity
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  have a3 := abs_nonneg C₃
  rw [hE, hqu]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hq0) with hq | hq
  · have hq' : q = 1 := hq.symm
    subst hq'
    have hχ1 : χ = 1 := DirichletCharacter.level_one χ
    subst hχ1
    have h := h₁ u T hu hT
    have hA := zeta_const_bound hu
    simp only [Nat.cast_one, one_mul, Real.log_one, zero_add] at hE0 ⊢
    set E := u / T * Real.log (u * T) ^ 2
    set S := zsumR (1 : DirichletCharacter ℂ 1) 0 1 (fun ρ => 1 / ‖ρ‖)
    set A := Real.log (2 * Real.pi) + Real.log (1 - 1 / u ^ 2) / 2
    set Z := zsum (1 : DirichletCharacter ℂ 1) 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)
    have e : GlobalTheoryTheory.psi0 (1 : DirichletCharacter ℂ 1) u + Z =
        (psiChi (1 : DirichletCharacter ℂ 1) u - (u : ℂ) + Z + (A : ℂ)) - (A : ℂ) := by
      simp only [GlobalTheoryTheory.psi0, psiChi, if_true]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h' : C₁ * (Real.log u + E) ≤ |C₁| * (Real.log u + E) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have hL0 : 0 ≤ Real.log u := by linarith
    nlinarith [mul_nonneg a1 hS, mul_nonneg a2 hS, mul_nonneg a3 hS, mul_nonneg a2 hE0, mul_nonneg a3 hE0,
      mul_nonneg a2 hL0, mul_nonneg a3 hL0]
  · have hq' : 1 < q := hq
    have hne : χ ≠ 1 := by
      rintro rfl
      have := hχ
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at this
      omega
    have hχ' : χ⁻¹.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hχ
    have h := h₂ q χ hq' hχ u T hu hT
    have g := h₃ q χ⁻¹ hq' hχ'
    rw [zsum_inv_eq χ hχ] at g
    have gz := norm_zsum_inv_le χ
    set E := u / T * Real.log (q * u * T) ^ 2
    set S := zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)
    set Z := zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)
    set Y := zsum χ 0 1 (fun ρ => 1 / ρ)
    set D := deriv (DirichletCharacter.LFunction χ⁻¹) 1 / DirichletCharacter.LFunction χ⁻¹ 1
    set a : ℂ := ((Real.log (u - 1) / 2 : ℝ) : ℂ) with ha
    set b : ℂ := χ (-1) / 2 * ((Real.log (u + 1) : ℝ) : ℂ) with hb
    set c : ℂ := ((Real.log (q / (2 * Real.pi)) - Real.eulerMascheroniConstant : ℝ) : ℂ) with hc
    have hL0 : 0 ≤ Real.log u := by linarith
    have na : ‖a‖ ≤ Real.log u := by
      rw [ha, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have b1 : 0 ≤ Real.log (u - 1) := Real.log_nonneg (by linarith)
      have b2 : Real.log (u - 1) ≤ Real.log u := Real.log_le_log (by linarith) (by linarith)
      constructor <;> linarith
    have nb : ‖b‖ ≤ Real.log u := by
      have b1 : 0 ≤ Real.log (u + 1) := Real.log_nonneg (by linarith)
      have b2 : Real.log (u + 1) ≤ Real.log (u ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_pow] at b2
      have b3 := χ.norm_le_one (-1)
      rw [hb, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b1]
      simp only [Complex.norm_ofNat]
      push_cast at b2
      nlinarith
    have nc : ‖c‖ ≤ Real.log q + 16 * Real.log u := by
      have b1 := log_two_pi_bounds
      have b2 := Real.one_half_lt_eulerMascheroniConstant
      have b3 := Real.eulerMascheroniConstant_lt_two_thirds
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_le,
        Real.log_div (by positivity) (by positivity)]
      constructor <;> linarith [b1.1, b1.2]
    have n3 : Real.log (3 * q) ≤ 4 * (Real.log q + Real.log u) := by
      rw [Real.log_mul (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
      linarith
    have n30 : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
    have g' : ‖D - Y‖ ≤ |C₃| * (4 * (Real.log q + Real.log u)) :=
      g.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) n30).trans (mul_le_mul_of_nonneg_left n3 a3))
    have h' : C₂ * (Real.log u + E) ≤ |C₂| * (Real.log u + E) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have e : GlobalTheoryTheory.psi0 χ u + Z =
        (psiChi χ u + Z + a + b - (D + c)) - a - b + (D - Y) + Y + c := by
      simp only [GlobalTheoryTheory.psi0, psiChi, if_neg hne]
      ring
    rw [e]
    have t : ∀ w : ℂ, ‖w - a - b + (D - Y) + Y + c‖ ≤ ‖w‖ + ‖a‖ + ‖b‖ + ‖D - Y‖ + ‖Y‖ + ‖c‖ := by
      intro w
      have t1 := norm_add_le (w - a - b + (D - Y) + Y) c
      have t2 := norm_add_le (w - a - b + (D - Y)) Y
      have t3 := norm_add_le (w - a - b) (D - Y)
      have t4 := norm_sub_le (w - a) b
      have t5 := norm_sub_le w a
      linarith
    refine (t _).trans ?_
    nlinarith [mul_nonneg a1 hS, mul_nonneg a2 hS, mul_nonneg a3 hS, mul_nonneg a1 hE0, mul_nonneg a3 hE0,
      mul_nonneg a1 hL0, mul_nonneg a1 hlq, mul_nonneg a2 hlq]
end GlobalTheory.Mem.An.ExplUsed

-- Prove2me | solution 1 for GlobalTheory.SphJet.unitaryFlow_coeff_eq_of_taylor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:43:17.763744+00:00
-- url     : https://prove2.me/submissions/0b4fce4f-107d-488b-91db-79a63ef31b4b

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFlowCoeffEqOfTaylorSeries
import Theorems.hex_53.hex_f1.Thm_GlobalTheory_SphJet_UnitaryFlow_hasDerivAt_orbit
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_SphJet_UnitaryFlow_inner_skew
import Theorems.hex_8f.hex_cc.Thm_GlobalTheory_SphJet_UnitaryFlow_norm_inner_shift
import Theorems.hex_0e.hex_2c.Thm_GlobalTheory_SphJet_UnitaryFlow_factorial_two_mul_le
import Theorems.hex_18.hex_be.Thm_GlobalTheory_SphJet_UnitaryFlow_iteratedDeriv_chain
import Theorems.hex_14.hex_05.Thm_GlobalTheory_SphJet_UnitaryFlow_eq_of_iteratedDeriv_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_84.hex_20.Thm_GlobalTheory_SphJet_JetRel_sub
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_SphJet_formOf_apply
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
attribute [local simp] GlobalTheory.SphJet.formOf_apply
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
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
namespace GlobalTheory.SphJet.UnitaryFlow
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private theorem norm_sub_taylor_sum_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ℕ → ℝ → E) (M : ℕ → ℝ)
    (hV : ∀ m s, HasDerivAt (V m) (V (m + 1) s) s) (hM : ∀ m s, ‖V m s‖ ≤ M m) :
    ∀ (n m : ℕ) (t : ℝ), 0 ≤ t →
      ‖V m t - ∑ k ∈ Finset.range n, (t ^ k / (k.factorial : ℝ)) • V (m + k) 0‖ ≤
        t ^ n / (n.factorial : ℝ) * M (m + n) := by
  intro n
  induction n with
  | zero =>
    intro m t _
    simpa using hM m t
  | succ n ih =>
    intro m t ht
    have hsum : ∀ s : ℝ, HasDerivAt
        (fun s : ℝ => ∑ k ∈ Finset.range (n + 1), (s ^ k / (k.factorial : ℝ)) • V (m + k) 0)
        (∑ k ∈ Finset.range n, (s ^ k / (k.factorial : ℝ)) • V (m + 1 + k) 0) s := by
      intro s
      have e : (fun s : ℝ => ∑ k ∈ Finset.range (n + 1), (s ^ k / (k.factorial : ℝ)) • V (m + k) 0) =
          fun s : ℝ => (∑ k ∈ Finset.range n,
            (s ^ (k + 1) / ((k + 1).factorial : ℝ)) • V (m + 1 + k) 0) + V m 0 := by
        funext s
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show m + (k + 1) = m + 1 + k by omega]
      rw [e]
      have hterm : ∀ k ∈ Finset.range n, HasDerivAt
          (fun s : ℝ => (s ^ (k + 1) / ((k + 1).factorial : ℝ)) • V (m + 1 + k) 0)
          ((s ^ k / (k.factorial : ℝ)) • V (m + 1 + k) 0) s := by
        intro k _
        have hc : ((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1) / ((k + 1).factorial : ℝ) =
            s ^ k / (k.factorial : ℝ) := by
          rw [Nat.add_sub_cancel, Nat.factorial_succ]
          have hk : (k.factorial : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp
          try ring
        exact (((hasDerivAt_pow (k + 1) s).div_const ((k + 1).factorial : ℝ)).smul_const
          (V (m + 1 + k) 0)).congr_deriv (by rw [hc])
      exact (HasDerivAt.fun_sum hterm).add_const (V m 0)
    have hderiv : ∀ s : ℝ, HasDerivAt
        (fun s : ℝ => V m s - ∑ k ∈ Finset.range (n + 1), (s ^ k / (k.factorial : ℝ)) • V (m + k) 0)
        (V (m + 1) s - ∑ k ∈ Finset.range n, (s ^ k / (k.factorial : ℝ)) • V (m + 1 + k) 0) s :=
      fun s => (hV m s).sub (hsum s)
    have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ (n + 1) / ((n + 1).factorial : ℝ) * M (m + 1 + n))
        (s ^ n / (n.factorial : ℝ) * M (m + 1 + n)) s := by
      intro s
      have hc : ((n + 1 : ℕ) : ℝ) * s ^ (n + 1 - 1) / ((n + 1).factorial : ℝ) =
          s ^ n / (n.factorial : ℝ) := by
        rw [Nat.add_sub_cancel, Nat.factorial_succ]
        have hk : (n.factorial : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
        try ring
      exact (((hasDerivAt_pow (n + 1) s).div_const ((n + 1).factorial : ℝ)).mul_const
        (M (m + 1 + n))).congr_deriv (by rw [hc])
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ => (hderiv s).hasDerivWithinAt) (by simp [Finset.sum_range_succ']) hB
      (fun s hs => ih (m + 1) s hs.1) (show t ∈ Set.Icc (0 : ℝ) t from ⟨ht, le_rfl⟩)
    rw [show m + (n + 1) = m + 1 + n by omega]
    exact key
private theorem norm_unitary_sub_taylor_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℝ → (H →L[ℂ] H)) (x : ℕ → H) (h0 : U 0 = 1) (hadd : ∀ s t, U (s + t) = U s * U t)
    (hn : ∀ t v, ‖U t v‖ = ‖v‖) (hd : ∀ m, HasDerivAt (fun t => U t (x m)) (x (m + 1)) 0)
    (n : ℕ) (t : ℝ) :
    ‖U t (x 0) - ∑ k ∈ Finset.range n, (t ^ k / (k.factorial : ℝ)) • x k‖ ≤
      |t| ^ n / (n.factorial : ℝ) * ‖x n‖ := by
  have horb : ∀ m s, HasDerivAt (fun t => U t (x m)) (U s (x (m + 1))) s :=
    fun m s => UnitaryFlow.hasDerivAt_orbit U hadd (x m) (x (m + 1)) (hd m) s
  rcases le_or_gt 0 t with ht | ht
  · have e := norm_sub_taylor_sum_le (fun m s => U s (x m)) (fun m => ‖x m‖) horb
      (fun m s => (hn s (x m)).le) n 0 t ht
    simpa [h0, abs_of_nonneg ht] using e
  · have hV : ∀ m s, HasDerivAt (fun s : ℝ => ((-1 : ℝ) ^ m) • U (-s) (x m))
        (((-1 : ℝ) ^ (m + 1)) • U (-s) (x (m + 1))) s := by
      intro m s
      have e1 := (HasDerivAt.scomp s (horb m (-s)) (hasDerivAt_neg (x := s))).const_smul ((-1 : ℝ) ^ m)
      have e3 : HasDerivAt (fun s : ℝ => ((-1 : ℝ) ^ m) • U (-s) (x m))
          (((-1 : ℝ) ^ m) • ((-1 : ℝ) • U (-s) (x (m + 1)))) s := e1
      exact e3.congr_deriv (by rw [smul_smul, ← pow_succ])
    have e := norm_sub_taylor_sum_le (fun m s => ((-1 : ℝ) ^ m) • U (-s) (x m)) (fun m => ‖x m‖) hV
      (fun m s => by simp [norm_smul, hn]) n 0 (-t) (by linarith)
    have hs : ∀ k, ((-t) ^ k / (k.factorial : ℝ)) • ((-1 : ℝ) ^ k • U 0 (x k)) =
        (t ^ k / (k.factorial : ℝ)) • x k := by
      intro k
      have hm : (-t) ^ k * (-1 : ℝ) ^ k = t ^ k := by
        rw [← mul_pow]
        norm_num
      rw [h0, ContinuousLinearMap.one_apply, smul_smul, div_mul_eq_mul_div, hm]
    simp only [zero_add, neg_zero, hs, pow_zero, one_smul, neg_neg] at e
    rwa [abs_of_neg ht]
end GlobalTheory.SphJet.UnitaryFlow
namespace GlobalTheory.SphJet
open UnitaryFlow
end GlobalTheory.SphJet
end

set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open GlobalTheory GlobalTheory.SphJet
open UnitaryFlow
namespace GlobalTheory.SphJet
theorem _root_.solution : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : ℝ → (H →L[ℂ] H)) (x : ℕ → H) (y : H) (φ φ₀ : ℝ → ℂ), U 0 = 1 → (∀ s t, U (s + t) = U s * U t) → (∀ t v, ‖U t v‖ = ‖v‖) → (∀ m, HasDerivAt (fun t => U t (x m)) (x (m + 1)) 0) → AnalyticOnNhd ℝ φ Set.univ → AnalyticAt ℝ φ₀ 0 → (∀ m, iteratedDeriv m φ 0 = ⟪y, x m⟫_ℂ) → (∀ m, iteratedDeriv m φ₀ 0 = ⟪x 0, x m⟫_ℂ) → ∀ t, φ t = ⟪y, U t (x 0)⟫_ℂ := by
  intro H _ _ U x y φ φ₀ h0 hadd hn hd hφ hφ₀ hφd hφ₀d t
  have hskew := fun i k => UnitaryFlow.inner_skew U x h0 hn hd i k
  have hshift := UnitaryFlow.norm_inner_shift x hskew
  obtain ⟨p, r, hp⟩ := hφ₀
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨C, hC, hCb⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
  have hρpos : (0 : ℝ) < ρ := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hρ0)
  have hdiag : ∀ n, ‖⟪x 0, x n⟫_ℂ‖ * (ρ : ℝ) ^ n ≤ n.factorial * C := by
    intro n
    have e2 : ⟪x 0, x n⟫_ℂ = (n.factorial : ℂ) * p n (fun _ => 1) := by
      rw [← hφ₀d n, ← nsmul_eq_mul, hp.factorial_smul 1 n]
      try rfl
    have e3 : ‖p n (fun _ => 1)‖ ≤ ‖p n‖ := by
      simpa using (p n).le_opNorm (fun _ => (1 : ℝ))
    rw [e2, norm_mul, Complex.norm_natCast]
    have hf : (0 : ℝ) ≤ n.factorial := by positivity
    calc (n.factorial : ℝ) * ‖p n fun _ => 1‖ * (ρ : ℝ) ^ n
        ≤ n.factorial * (‖p n‖ * (ρ : ℝ) ^ n) := by
          rw [mul_assoc]
          gcongr
      _ ≤ n.factorial * C := by gcongr; exact hCb n
  set ρ2 : NNReal := ρ / 2 with hρ2def
  have hρ2 : (ρ2 : ℝ) = ρ / 2 := by simp [hρ2def]
  have hρ2pos : (0 : ℝ) < ρ2 := by rw [hρ2]; positivity
  have hxb : ∀ m, ‖x m‖ * (ρ2 : ℝ) ^ m ≤ m.factorial * Real.sqrt C := by
    intro m
    have hsq : ‖x m‖ ^ 2 = ‖⟪x 0, x (m + m)⟫_ℂ‖ := by
      rw [← hshift m m, inner_self_eq_norm_sq_to_K]
      simp
    have h3 : (‖x m‖ * (ρ : ℝ) ^ m) ^ 2 ≤ (2 ^ m * m.factorial) ^ 2 * C := by
      calc (‖x m‖ * (ρ : ℝ) ^ m) ^ 2 = ‖⟪x 0, x (m + m)⟫_ℂ‖ * (ρ : ℝ) ^ (m + m) := by
            rw [mul_pow, hsq, ← pow_mul, show m * 2 = m + m by ring]
        _ ≤ (m + m).factorial * C := hdiag (m + m)
        _ ≤ 2 ^ (2 * m) * m.factorial ^ 2 * C := by
            rw [← two_mul]
            exact mul_le_mul_of_nonneg_right (UnitaryFlow.factorial_two_mul_le m) hC.le
        _ = (2 ^ m * m.factorial) ^ 2 * C := by ring
    have h4 : ‖x m‖ * (ρ : ℝ) ^ m ≤ 2 ^ m * m.factorial * Real.sqrt C := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ m * m.factorial),
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 ^ m * m.factorial) ^ 2) C]
      exact (le_abs_self _).trans (Real.abs_le_sqrt h3)
    have h5 : (0 : ℝ) < 2 ^ m := by positivity
    calc ‖x m‖ * (ρ2 : ℝ) ^ m = ‖x m‖ * (ρ : ℝ) ^ m / 2 ^ m := by
          rw [hρ2, div_pow]
          ring
      _ ≤ 2 ^ m * m.factorial * Real.sqrt C / 2 ^ m := by gcongr
      _ = m.factorial * Real.sqrt C := by
          field_simp
          try ring
  have hkey : ∀ n (s : ℝ), |s| ^ n / (n.factorial : ℝ) * ‖x n‖ ≤
      Real.sqrt C * (|s| / ρ2) ^ n := by
    intro n s
    have hf : (0 : ℝ) < n.factorial := by positivity
    have hr : (0 : ℝ) < (ρ2 : ℝ) ^ n := by positivity
    have hr' : (ρ2 : ℝ) ≠ 0 := hρ2pos.ne'
    have hf' : (n.factorial : ℝ) ≠ 0 := hf.ne'
    have h := hxb n
    calc |s| ^ n / (n.factorial : ℝ) * ‖x n‖
        = |s| ^ n * (‖x n‖ * (ρ2 : ℝ) ^ n) / (n.factorial * (ρ2 : ℝ) ^ n) := by
          field_simp
          try ring
      _ ≤ |s| ^ n * (n.factorial * Real.sqrt C) / (n.factorial * (ρ2 : ℝ) ^ n) := by gcongr
      _ = Real.sqrt C * (|s| / ρ2) ^ n := by
          rw [div_pow]
          field_simp
          try ring
  let P : FormalMultilinearSeries ℝ ℝ H := fun n =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (((n.factorial : ℝ))⁻¹ • x n)
  have hPn : ∀ n, ‖P n‖ = ‖x n‖ / n.factorial := by
    intro n
    simp [P, ContinuousMultilinearMap.norm_mkPiRing, norm_smul, div_eq_inv_mul]
  have hPb : ∀ n, ‖P n‖ * (ρ2 : ℝ) ^ n ≤ Real.sqrt C := by
    intro n
    have hf : (0 : ℝ) < n.factorial := by positivity
    rw [hPn, div_mul_eq_mul_div, div_le_iff₀ hf]
    linarith [hxb n]
  have hterm : ∀ n (s : ℝ), P n (fun _ => s) = (s ^ n / (n.factorial : ℝ)) • x n := by
    intro n s
    simp [P, ContinuousMultilinearMap.mkPiRing_apply, smul_smul, div_eq_mul_inv]
  have hser : HasFPowerSeriesOnBall (fun t => U t (x 0)) P 0 ρ2 := by
    refine ⟨P.le_radius_of_bound _ hPb, ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hρ2pos),
      fun {s} hs => ?_⟩
    have hs' : |s| < ρ2 := by
      rw [Metric.mem_eball, edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, Real.dist_eq,
        sub_zero] at hs
      exact hs
    have hq0 : 0 ≤ |s| / ρ2 := by positivity
    have hq : |s| / ρ2 < 1 := (div_lt_one hρ2pos).mpr hs'
    have hnb : ∀ n, ‖(s ^ n / (n.factorial : ℝ)) • x n‖ ≤ Real.sqrt C * (|s| / ρ2) ^ n := by
      intro n
      rw [norm_smul, norm_div, norm_pow, Real.norm_natCast, Real.norm_eq_abs]
      exact hkey n s
    simp only [hterm, zero_add]
    rw [hasSum_iff_tendsto_nat_of_summable_norm (Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) hnb ((summable_geometric_of_lt_one hq0 hq).mul_left _)),
      tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => Real.sqrt C * (|s| / ρ2) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul (Real.sqrt C)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    exact (norm_sub_rev _ _).trans_le ((UnitaryFlow.norm_unitary_sub_taylor_le U x h0 hadd hn hd n s).trans (hkey n s))
  have hψ : AnalyticOnNhd ℝ (fun t => ⟪y, U t (x 0)⟫_ℂ) Set.univ := by
    intro s _
    have h1 := hser.comp_sub s
    have h2 := (((innerSL ℂ y).comp (U s)).restrictScalars ℝ).comp_hasFPowerSeriesOnBall h1
    have h3 := h2.analyticAt
    rw [zero_add] at h3
    refine h3.congr (Filter.Eventually.of_forall fun z => ?_)
    show ⟪y, U s (U (z - s) (x 0))⟫_ℂ = ⟪y, U z (x 0)⟫_ℂ
    have e := hadd s (z - s)
    rw [show s + (z - s) = z by ring] at e
    rw [e]
    rfl
  have hg : ∀ m s, HasDerivAt (fun t => ⟪y, U t (x m)⟫_ℂ) ⟪y, U s (x (m + 1))⟫_ℂ s := by
    intro m s
    have e := (hasDerivAt_const s y).inner ℂ
      (UnitaryFlow.hasDerivAt_orbit U hadd (x m) (x (m + 1)) (hd m) s)
    simpa using e
  have hderivs : ∀ m, iteratedDeriv m φ 0 = iteratedDeriv m (fun t => ⟪y, U t (x 0)⟫_ℂ) 0 := by
    intro m
    have hc : iteratedDeriv m (fun t => ⟪y, U t (x 0)⟫_ℂ) = fun t => ⟪y, U t (x m)⟫_ℂ :=
      UnitaryFlow.iteratedDeriv_chain (fun m t => ⟪y, U t (x m)⟫_ℂ) hg m
    rw [hφd m, hc]
    simp [h0]
  exact UnitaryFlow.eq_of_iteratedDeriv_eq φ _ hφ hψ hderivs t
end GlobalTheory.SphJet

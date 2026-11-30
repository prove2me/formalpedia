-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.terminal_gradient_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:46:41.115062+00:00
-- url     : https://prove2.me/submissions/6faa7407-3a87-49e0-9728-a7f6de3ddaa8

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Theorems.hex_63.hex_a9.Thm_V7_Stage3BelowTwoS3F_exists_minimizer_at_radius
import Theorems.hex_88.hex_be.Thm_V7_Stage3BelowTwoS3F_horizon_ge
import Theorems.hex_a5.hex_46.Thm_V7_Stage3BelowTwoS3F_one_le_horizon
import Theorems.hex_8d.hex_ce.Thm_V7_Stage3BelowTwoS3F_sInf_range_eq_of_min
import Theorems.hex_8a.hex_a7.Thm_V7_Stage3BelowTwoS3F_cocoPairHolds_exact_iff
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_06.hex_e3.Thm_V7_Stage3BelowTwoS3F_coefficient_assumptions
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_2d.hex_54.Thm_V7_Stage3BelowTwoS3F_dual_dynamics
import Theorems.hex_42.hex_29.Thm_V7_Stage3BelowTwoS3F_dual_queried_at
import Theorems.hex_7e.hex_96.Thm_V7_Stage3BelowTwoS3F_dual_trace_exact
import Theorems.hex_0a.hex_b1.Thm_V7_Stage3BelowTwoS3F_dual_trace_length
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_9f.hex_48.Thm_V7_Stage3BelowTwoS3F_normalizedGradient_phaseTwo
import Theorems.hex_5b.hex_5e.Thm_V7_Stage3BelowTwoS3F_normalized_bddBelow
import Theorems.hex_1a.hex_0c.Thm_V7_Stage3BelowTwoS3F_normalized_convex
import Theorems.hex_ee.hex_ea.Thm_V7_Stage3BelowTwoS3F_normalized_coordinateGradient
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_99.hex_b4.Thm_V7_Stage3BelowTwoS3F_primal_dynamics
import Theorems.hex_8a.hex_83.Thm_V7_Stage3BelowTwoS3F_primal_queried_at
import Theorems.hex_cd.hex_7e.Thm_V7_Stage3BelowTwoS3F_primal_trace_exact
import Theorems.hex_96.hex_a9.Thm_V7_Stage3BelowTwoS3F_primal_trace_length
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_8d.hex_db.Thm_V7_Stage3BelowTwoS3F_weight_pos
import Theorems.hex_ac.hex_bd.Thm_V7_Stage3BelowTwo_belowPrimal
import Theorems.hex_83.hex_a3.Thm_V7_belowGuardScaling
import Theorems.hex_21.hex_74.Thm_V7_belowPrimal
import Theorems.hex_7a.hex_75.Thm_V7_belowTerminalGradient
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt



set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p eps M D : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (inst : PositiveInstance p d x0) (hDR : inst.R ≤ D)
    (hP : ∀ k < horizon p eps M D, cocoPairHolds p M
      (phaseOneObs p eps M D x0 inst.oracle k)
      (phaseOneObs p eps M D x0 inst.oracle (k + 1)))
    (hQ : ∀ k < horizon p eps M D, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 inst.oracle k)
      (phaseTwoObs p eps M D x0 inst.oracle (k + 1))) :
    lpNorm (conjugateExponent p)
      (phaseTwoObs p eps M D x0 inst.oracle (horizon p eps M D)).gradient ≤ eps := by
  let n := horizon p eps M D
  have hsigma : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨xstar, hxstar, hradius⟩ := exists_minimizer_at_radius inst hp
  have hxD : lpNorm p (xstar - x0) ≤ D := hradius.trans_le hDR
  let z : Point d := (1 / D) • (xstar - x0)
  have hzphys : x0 + D • z = xstar := by
    dsimp [z]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hD.ne']
    ring
  have hznorm : lpNorm p z ≤ 1 := by
    change O3.lpNorm p ((1 / D) • (xstar - x0)) ≤ 1
    rw [O3.Stage2RouteC.lpNorm_smul hp.le, abs_of_pos (one_div_pos.mpr hD)]
    simpa [div_eq_mul_inv, mul_comm] using (div_le_one hD).2 hxD
  let oracle₁ := phaseOneOracle x0 M D inst.oracle
  let fstar₁ := oracle₁.value z
  let pdata := primalData p n oracle₁ z fstar₁
  have hzmin₁ : ∀ y, oracle₁.value z ≤ oracle₁.value y := by
    intro y
    dsimp [oracle₁, phaseOneOracle, normalizedPairOracle]
    rw [hzphys]
    exact div_le_div_of_nonneg_right (by linarith [hxstar (x0 + D • y)])
      (mul_nonneg hM.le (sq_nonneg D))
  have hpguards : ∀ k < n,
      FunctionBregman oracle₁.value oracle₁.gradient
          (primalState p n oracle₁ k).x (primalState p n oracle₁ (k + 1)).x ≥
        (1 / 2) * (lpNorm (conjugateExponent p)
          (oracle₁.gradient (primalState p n oracle₁ k).x -
            oracle₁.gradient (primalState p n oracle₁ (k + 1)).x)) ^ (2 : ℕ) := by
    intro k hk
    have hphys := hP k (by simpa [n] using hk)
    have hguard : CocoercivityGuard p M inst.oracle
        (phaseOneObs p eps M D x0 inst.oracle k).point
        (phaseOneObs p eps M D x0 inst.oracle (k + 1)).point := by
      exact (cocoPairHolds_exact_iff p M inst.oracle _ _).1 hphys
    have hs := (belowGuardScaling p M D hp hM hD d inst.oracle x0
      (primalState p n oracle₁ k).x (primalState p n oracle₁ (k + 1)).x).2.2
    apply hs.2
    simpa [phaseOneObs, phaseOneState, oracle₁, n,
      O3.PairOracle.observe] using hguard
  have hpass : BelowPrimalAssumptions pdata := by
    have hdyn := primal_dynamics p n (one_le_horizon hp heps hM hD)
      oracle₁ z fstar₁
    rcases hdyn with ⟨hn, hu0, hun, hdwn, hw, hs0, hv0, hx0, hstep⟩
    refine ⟨⟨hn, hu0, hun, hdwn, hw, hs0, hv0, hx0, hstep⟩,
      normalized_convex inst x0 hM hD,
      normalized_coordinateGradient inst x0 hM hD, rfl, hzmin₁,
      hu0, hun, hdwn, hw, hs0, hv0, hx0, ?_,
      primal_trace_exact p n oracle₁, primal_trace_length p n oracle₁, ?_⟩
    · intro k hk
      exact ⟨(hstep k hk).1, (hstep k hk).2.1, (hstep k hk).2.2,
        hpguards k hk⟩
    · intro k hk
      exact primal_queried_at p n oracle₁ k hk
  have hprimal := belowPrimal p hp hp2 d n pdata hpass
  have hh : belowH p z ≤ 1 / (2 * (p - 1)) := by
    unfold belowH
    have hz0 := O3.lpNorm_nonneg p z
    have hsquare : (lpNorm p z) ^ (2 : ℕ) ≤ 1 := by nlinarith
    have hc : 0 ≤ 1 / (2 * (p - 1)) := by positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsquare hc
  have hgap₁ : oracle₁.value (primalState p n oracle₁ n).x - fstar₁ ≤
      1 / (2 * (p - 1) * weight n n) := by
    change oracle₁.value (primalState p n oracle₁ n).x - fstar₁ ≤
      belowH p z / weight n n at hprimal
    have hw := weight_pos (one_le_horizon hp heps hM hD) le_rfl
    calc
      _ ≤ belowH p z / weight n n := hprimal
      _ ≤ (1 / (2 * (p - 1))) / weight n n :=
        div_le_div_of_nonneg_right hh hw.le
      _ = _ := by field_simp [hsigma.ne', hw.ne']
  let center := phaseTwoCenter p eps M D x0 inst.oracle
  let oracle₂ := phaseTwoOracle p eps M D x0 inst.oracle
  let ddata := dualData p n oracle₂
  let z₂ : Point d := (1 / D) • (xstar - center)
  have hz₂phys : center + D • z₂ = xstar := by
    dsimp [z₂]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hD.ne']
    ring
  have hzmin₂ : ∀ y, oracle₂.value z₂ ≤ oracle₂.value y := by
    intro y
    dsimp [oracle₂, phaseTwoOracle, normalizedPairOracle]
    rw [hz₂phys]
    exact div_le_div_of_nonneg_right (by linarith [hxstar (center + D • y)])
      (mul_nonneg hM.le (sq_nonneg D))
  have hqguards : ∀ k < n,
      FunctionBregman oracle₂.value oracle₂.gradient
          (dualQ p n oracle₂ k) (dualQ p n oracle₂ (k + 1)) ≥
        (1 / 2) * (lpNorm (conjugateExponent p)
          (oracle₂.gradient (dualQ p n oracle₂ k) -
            oracle₂.gradient (dualQ p n oracle₂ (k + 1)))) ^ (2 : ℕ) := by
    intro k hk
    have hphys := hQ k (by simpa [n] using hk)
    have hguard : CocoercivityGuard p M inst.oracle
        (phaseTwoObs p eps M D x0 inst.oracle k).point
        (phaseTwoObs p eps M D x0 inst.oracle (k + 1)).point :=
      (cocoPairHolds_exact_iff p M inst.oracle _ _).1 hphys
    have hs := (belowGuardScaling p M D hp hM hD d inst.oracle center
      (dualQ p n oracle₂ k) (dualQ p n oracle₂ (k + 1))).2.2
    apply hs.2
    simpa [phaseTwoObs, center, oracle₂, n, O3.PairOracle.observe] using hguard
  have hdass : BelowDualAssumptions ddata := by
    have hdyn := dual_dynamics p n (one_le_horizon hp heps hM hD) oracle₂
    refine ⟨hdyn, normalized_convex inst center hM hD,
      normalized_coordinateGradient inst center hM hD,
      normalized_bddBelow inst center hM hD,
      coefficient_assumptions n (one_le_horizon hp heps hM hD),
      dual_trace_exact p n oracle₂, dual_trace_length p n oracle₂,
      (fun k hk => dual_queried_at p n oracle₂ k hk), (fun k hk => rfl),
      hdyn.2.2.1, hdyn.2.2.2, hqguards⟩
  have hdual := (belowTerminalGradient p hp hp2 d n ddata hdass).2
  have hsinf₂ : sInf (Set.range oracle₂.value) = oracle₂.value z₂ :=
    sInf_range_eq_of_min oracle₂.value z₂ hzmin₂
  change belowHstar p (oracle₂.gradient (dualQ p n oracle₂ n)) ≤
    (oracle₂.value (dualQ p n oracle₂ 0) - sInf (Set.range oracle₂.value)) /
      weight n n at hdual
  rw [hsinf₂] at hdual
  have hlink : oracle₂.value (dualQ p n oracle₂ 0) - oracle₂.value z₂ =
      oracle₁.value (primalState p n oracle₁ n).x - fstar₁ := by
    simp only [dualQ_zero]
    have hcenter : center = x0 + D • (primalState p n oracle₁ n).x := by
      rfl
    change
      ((inst.oracle.value (center + D • (0 : Point d)) -
          inst.oracle.value center) / (M * D ^ 2) -
        (inst.oracle.value (center + D • z₂) - inst.oracle.value center) /
          (M * D ^ 2)) =
      ((inst.oracle.value
          (x0 + D • (primalState p n oracle₁ n).x) -
            inst.oracle.value x0) / (M * D ^ 2) -
        (inst.oracle.value (x0 + D • z) - inst.oracle.value x0) /
          (M * D ^ 2))
    simp only [smul_zero, add_zero]
    rw [hz₂phys, hzphys]
    rw [hcenter]
    ring
  rw [hlink] at hdual
  have hstar : ((p - 1) / 2) *
      (lpNorm (conjugateExponent p) (oracle₂.gradient (dualQ p n oracle₂ n))) ^
        (2 : ℕ) ≤ 1 / (2 * (p - 1) * (weight n n) ^ (2 : ℕ)) := by
    change belowHstar p (oracle₂.gradient (dualQ p n oracle₂ n)) ≤ _
    have hw := weight_pos (one_le_horizon hp heps hM hD) le_rfl
    have hdiv := div_le_div_of_nonneg_right hgap₁ hw.le
    have heq : (1 / (2 * (p - 1) * weight n n)) / weight n n =
        1 / (2 * (p - 1) * (weight n n) ^ (2 : ℕ)) := by
      field_simp [hsigma.ne', hw.ne']
    exact hdual.trans (hdiv.trans_eq heq)
  have hnormF : lpNorm (conjugateExponent p)
      (oracle₂.gradient (dualQ p n oracle₂ n)) ≤ 1 / ((p - 1) * weight n n) := by
    have hg0 := O3.lpNorm_nonneg (conjugateExponent p)
      (oracle₂.gradient (dualQ p n oracle₂ n))
    have hw := weight_pos (one_le_horizon hp heps hM hD) le_rfl
    have hrhs : 0 ≤ 1 / ((p - 1) * weight n n) := by positivity
    have heq : ((p - 1) / 2) *
          (1 / ((p - 1) * weight n n)) ^ (2 : ℕ) =
        1 / (2 * (p - 1) * (weight n n) ^ (2 : ℕ)) := by
      field_simp [hsigma.ne', hw.ne']
    have hsq : ((p - 1) / 2) *
          (lpNorm (conjugateExponent p)
            (oracle₂.gradient (dualQ p n oracle₂ n))) ^ (2 : ℕ) ≤
        ((p - 1) / 2) *
          (1 / ((p - 1) * weight n n)) ^ (2 : ℕ) := by
      rw [heq]
      exact hstar
    have hc : 0 < (p - 1) / 2 := by positivity
    have hsqraw :
        (lpNorm (conjugateExponent p)
          (oracle₂.gradient (dualQ p n oracle₂ n))) ^ (2 : ℕ) ≤
          (1 / ((p - 1) * weight n n)) ^ (2 : ℕ) := by
      exact (mul_le_mul_iff_left₀ hc).mp (by simpa [mul_comm] using hsq)
    exact (sq_le_sq₀ hg0 hrhs).mp hsqraw
  have hbudget : 1 / ((p - 1) * weight n n) ≤ eps / (M * D) := by
    rw [weight_at]
    have hnreal := horizon_ge p eps M D
    have hratio : 0 ≤ M * D / ((p - 1) * eps) := by positivity
    have hsqrtSq := Real.sq_sqrt hratio
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have hcore : 4 * M * D ≤ (p - 1) * eps * (n : ℝ) ^ 2 := by
      change 2 * Real.sqrt (M * D / ((p - 1) * eps)) ≤ (n : ℝ) at hnreal
      have hsqrt0 : 0 ≤ Real.sqrt (M * D / ((p - 1) * eps)) :=
        Real.sqrt_nonneg _
      have hsqbound :
          (2 * Real.sqrt (M * D / ((p - 1) * eps))) ^ (2 : ℕ) ≤
            (n : ℝ) ^ (2 : ℕ) :=
        (sq_le_sq₀ (by positivity) hn0).2 hnreal
      have hid : 4 * M * D = (p - 1) * eps *
          (2 * Real.sqrt (M * D / ((p - 1) * eps))) ^ (2 : ℕ) := by
        calc
          4 * M * D = 4 * ((p - 1) * eps) *
              (M * D / ((p - 1) * eps)) := by
            field_simp [hsigma.ne', heps.ne']
          _ = 4 * ((p - 1) * eps) *
              (Real.sqrt (M * D / ((p - 1) * eps))) ^ (2 : ℕ) := by
            rw [hsqrtSq]
          _ = _ := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hsqbound (by positivity)
    have hden : 0 < (p - 1) * ((n : ℝ) ^ 2 / 4) := by
      have hnpos : 0 < (n : ℝ) := by
        exact_mod_cast one_le_horizon hp heps hM hD
      positivity
    have hMD : 0 < M * D := mul_pos hM hD
    rw [div_le_div_iff₀ hden hMD]
    nlinarith
  have hnormNorm := hnormF.trans hbudget
  have hscale : lpNorm (conjugateExponent p)
      (oracle₂.gradient (dualQ p n oracle₂ n)) =
      (1 / (M * D)) * lpNorm (conjugateExponent p)
        (phaseTwoObs p eps M D x0 inst.oracle n).gradient := by
    rw [← normalizedGradient_phaseTwo]
    change O3.lpNorm (O3.conjugateExponent p)
      ((1 / (M * D)) • _) = _
    rw [O3.Stage2RouteC.lpNorm_smul
      (O3.one_lt_conjugateExponent hp).le,
      abs_of_pos (one_div_pos.mpr (mul_pos hM hD))]
  rw [hscale] at hnormNorm
  have hMD := mul_pos hM hD
  have hnormNorm' : (1 / (M * D)) *
      lpNorm (conjugateExponent p)
        (phaseTwoObs p eps M D x0 inst.oracle n).gradient ≤
      (1 / (M * D)) * eps := by
    simpa [div_eq_mul_inv, mul_comm] using hnormNorm
  exact (mul_le_mul_iff_left₀ (one_div_pos.mpr hMD)).mp
    (by simpa [mul_comm] using hnormNorm')
end V7.Stage3BelowTwoS3F

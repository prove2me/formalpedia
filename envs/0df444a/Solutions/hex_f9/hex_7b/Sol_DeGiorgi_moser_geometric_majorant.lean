-- Prove2me | solution 1 for DeGiorgi.moser_geometric_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:54:50.469822+00:00
-- url     : https://prove2.me/submissions/93305c92-6795-467a-9c87-ba7cf3f10ff0

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Theorems.hex_4d.hex_f9.Thm_DeGiorgi_moserDecayRatio_sum_le_half_dim
import Theorems.hex_f6.hex_3e.Thm_DeGiorgi_moserDecayRatio_weighted_sum_le_tsum
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_15.hex_41.Thm_DeGiorgi_moserDecayRatio_lt_one
import Theorems.hex_db.hex_5f.Thm_DeGiorgi_moserDecayRatio_nonneg
import Theorems.hex_33.hex_1f.Thm_DeGiorgi_one_le_C_MoserAnchor
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀) :
    ∀ n,
      moserIterMajorant (d := d) A (u := u) p₀ n ≤
        moserLinftyMajorant (d := d) A (u := u) p₀ := by
  intro n
  let q : ℝ := moserDecayRatio d
  let S : ℝ := Finset.sum (Finset.range n) (fun i => q ^ i)
  let T : ℝ := Finset.sum (Finset.range n) (fun i => (i : ℝ) * q ^ i)
  let I : ℝ := ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ p₀ ∂volume
  let B : ℝ := (32 : ℝ) * C_MoserAnchor d
  let r : ℝ := p₀ / (p₀ - 1)
  have hp₀_pos : 0 < p₀ := by
    linarith
  have hp₀m1_pos : 0 < p₀ - 1 := by
    linarith
  have hq_nonneg : 0 ≤ q := by
    simpa [q] using moserDecayRatio_nonneg (d := d) hd
  have hq_lt_one : q < 1 := by
    simpa [q] using moserDecayRatio_lt_one (d := d) hd
  have hS_le : S ≤ (d : ℝ) / 2 := by
    simpa [q, S] using moserDecayRatio_sum_le_half_dim (d := d) hd n
  have hT_le : T ≤ ∑' i : ℕ, (i : ℝ) * q ^ i := by
    simpa [q, T] using moserDecayRatio_weighted_sum_le_tsum (d := d) hd n
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    refine Finset.sum_nonneg ?_
    intro i hi
    exact pow_nonneg hq_nonneg i
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    refine Finset.sum_nonneg ?_
    intro i hi
    positivity
  have h2S_le : 2 * S ≤ (d : ℝ) := by
    linarith
  have hanchor_nonneg : 0 ≤ C_MoserAnchor d := by
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d))
  have hB_ge_one : 1 ≤ B := by
    dsimp [B]
    nlinarith [one_le_C_MoserAnchor (d := d)]
  have hB_nonneg : 0 ≤ B := by
    linarith
  have hΛ_ge_one : 1 ≤ A.1.Λ := by
    simpa [A.2] using A.1.hΛ
  have hr_gt_one : 1 < r := by
    dsimp [r]
    exact (one_lt_div hp₀m1_pos).2 (by linarith)
  have hr_ge_one : 1 ≤ r := hr_gt_one.le
  have hr_nonneg : 0 ≤ r := by
    linarith
  have hstep_nonneg : 0 ≤ moserStepConst (d := d) A p₀ := by
    dsimp [moserStepConst, r]
    refine mul_nonneg ?_ (by positivity)
    refine mul_nonneg ?_ A.1.Λ_nonneg
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hanchor_nonneg
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    refine integral_nonneg ?_
    intro x
    positivity
  have hB_pow_le : B ^ S ≤ B ^ ((d : ℝ) / 2) := by
    exact Real.rpow_le_rpow_of_exponent_le hB_ge_one hS_le
  have hΛ_pow_le : A.1.Λ ^ S ≤ A.1.Λ ^ ((d : ℝ) / 2) := by
    exact Real.rpow_le_rpow_of_exponent_le hΛ_ge_one hS_le
  have hr_sq_pow_le : (r ^ (2 : ℝ)) ^ S ≤ r ^ (d : ℝ) := by
    have hpow_le : r ^ (2 * S) ≤ r ^ (d : ℝ) := by
      exact Real.rpow_le_rpow_of_exponent_le hr_ge_one h2S_le
    simpa [Real.rpow_mul hr_nonneg] using hpow_le
  have hstep_eq_base :
      moserStepConst (d := d) A p₀ = ((B * A.1.Λ) * r ^ (2 : ℝ)) := by
    calc
      moserStepConst (d := d) A p₀
          = (32 : ℝ) * C_MoserAnchor d * A.1.Λ * (p₀ / (p₀ - 1)) ^ 2 := by
              rfl
      _ = ((B * A.1.Λ) * r ^ (2 : ℕ)) := by
            dsimp [B, r]
      _ = ((B * A.1.Λ) * r ^ (2 : ℝ)) := by
            exact congrArg (fun t : ℝ => (B * A.1.Λ) * t) (Real.rpow_natCast r 2).symm
  have hstep_eq :
      moserStepConst (d := d) A p₀ ^ S =
        B ^ S * A.1.Λ ^ S * (r ^ (2 : ℝ)) ^ S := by
    have hBmul_nonneg : 0 ≤ B * A.1.Λ := by
      exact mul_nonneg hB_nonneg A.1.Λ_nonneg
    calc
      moserStepConst (d := d) A p₀ ^ S = ((B * A.1.Λ) * r ^ (2 : ℝ)) ^ S := by
        rw [hstep_eq_base]
      _ = (B * A.1.Λ) ^ S * (r ^ (2 : ℝ)) ^ S := by
        rw [Real.mul_rpow hBmul_nonneg (by positivity : 0 ≤ r ^ (2 : ℝ))]
      _ = B ^ S * A.1.Λ ^ S * (r ^ (2 : ℝ)) ^ S := by
        rw [Real.mul_rpow hB_nonneg A.1.Λ_nonneg]
  have hstep_le :
      moserStepConst (d := d) A p₀ ^ S ≤
        B ^ ((d : ℝ) / 2) * A.1.Λ ^ ((d : ℝ) / 2) * r ^ (d : ℝ) := by
    rw [hstep_eq]
    have hBA_le :
        B ^ S * A.1.Λ ^ S ≤ B ^ ((d : ℝ) / 2) * A.1.Λ ^ ((d : ℝ) / 2) := by
      exact mul_le_mul hB_pow_le hΛ_pow_le
        (Real.rpow_nonneg A.1.Λ_nonneg _)
        (Real.rpow_nonneg hB_nonneg _)
    have hstep_le' :
        (B ^ S * A.1.Λ ^ S) * (r ^ (2 : ℝ)) ^ S ≤
          (B ^ ((d : ℝ) / 2) * A.1.Λ ^ ((d : ℝ) / 2)) * r ^ (d : ℝ) := by
      exact mul_le_mul hBA_le hr_sq_pow_le
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ r ^ (2 : ℝ)) _)
        (mul_nonneg (Real.rpow_nonneg hB_nonneg _) (Real.rpow_nonneg A.1.Λ_nonneg _))
    simpa [mul_assoc] using hstep_le'
  have h4_le :
      (4 : ℝ) ^ T ≤ 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) := by
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hT_le
  have hgeom_le :
      moserStepConst (d := d) A p₀ ^ S * 4 ^ T ≤
        (B ^ ((d : ℝ) / 2) * 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i)) *
          A.1.Λ ^ ((d : ℝ) / 2) * r ^ (d : ℝ) := by
    have hmul_le :
        (moserStepConst (d := d) A p₀ ^ S) * (4 : ℝ) ^ T ≤
          (B ^ ((d : ℝ) / 2) * A.1.Λ ^ ((d : ℝ) / 2) * r ^ (d : ℝ)) *
            4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) := by
      exact mul_le_mul hstep_le h4_le
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
        (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hB_nonneg _) (Real.rpow_nonneg A.1.Λ_nonneg _))
          (Real.rpow_nonneg hr_nonneg _))
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul_le
  have hC_le :
      (B ^ ((d : ℝ) / 2) * 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i)) *
          A.1.Λ ^ ((d : ℝ) / 2) * r ^ (d : ℝ) ≤
        C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) * r ^ (d : ℝ) := by
    have hC_base :
        B ^ ((d : ℝ) / 2) * 4 ^ (∑' i : ℕ, (i : ℝ) * q ^ i) ≤ C_Moser d := by
      dsimp [B, q]
      rw [C_Moser, dif_pos hd]
      exact
        le_max_right (C_MoserAnchor d)
          (((32 : ℝ) * C_MoserAnchor d) ^ ((d : ℝ) / 2) *
            4 ^ (∑' n : ℕ, (n : ℝ) * moserDecayRatio d ^ n))
    have hfactor_nonneg : 0 ≤ A.1.Λ ^ ((d : ℝ) / 2) * r ^ (d : ℝ) := by
      exact mul_nonneg (Real.rpow_nonneg A.1.Λ_nonneg _) (Real.rpow_nonneg hr_nonneg _)
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (mul_le_mul_of_nonneg_right hC_base hfactor_nonneg)
  have hinside_le :
      moserStepConst (d := d) A p₀ ^ S * 4 ^ T * I ≤
        C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) * r ^ (d : ℝ) * I := by
    exact mul_le_mul_of_nonneg_right (hgeom_le.trans hC_le) hI_nonneg
  have hinside_nonneg :
      0 ≤ moserStepConst (d := d) A p₀ ^ S * 4 ^ T * I := by
    exact mul_nonneg
      (mul_nonneg
        (Real.rpow_nonneg hstep_nonneg _)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))
      hI_nonneg
  have hroot_le :
      (moserStepConst (d := d) A p₀ ^ S * 4 ^ T * I) ^ (1 / p₀) ≤
        (C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) * r ^ (d : ℝ) * I) ^ (1 / p₀) := by
    refine Real.rpow_le_rpow hinside_nonneg hinside_le ?_
    positivity
  simpa [moserIterMajorant, moserLinftyMajorant, moserLinftyBoundPow, S, T, I, r] using hroot_le
end DeGiorgi

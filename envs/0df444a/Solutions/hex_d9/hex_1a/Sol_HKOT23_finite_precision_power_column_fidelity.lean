-- Prove2me | solution 1 for HKOT23.finite_precision_power_column_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T19:02:16.2346+00:00
-- url     : https://prove2.me/submissions/6aa19409-0d56-4041-9982-e4bf8c965a33

import Mathlib
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery

import Theorems.hex_d3.hex_e2.Thm_section5_power_column_estimator
set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace
theorem solution {d : ℕ} (hd : 1 ≤ d)
    (L : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (hL : IsSelfAdjoint L) (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1/2) (k : ℕ)
    (hiter : 400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(k+1))
    (hgood : ‖L-rankOne ℂ u u‖ ≤ Real.sqrt τ/1000)
    (j : Fin d) (hmax : ∀ i, ‖(L^(k+1)) (section5_coordinate_ket i)‖ ≤
      ‖(L^(k+1)) (section5_coordinate_ket j)‖)
    (raw : EuclideanSpace ℂ (Fin d))
    (hraw : ‖raw-(L^(k+1)) (section5_coordinate_ket j)‖ ≤
      (Real.sqrt τ/48) * ‖(L^(k+1)) (section5_coordinate_ket j)‖) :
    ‖NormedSpace.normalize raw‖ = 1 ∧
      1-τ ≤ ‖inner ℂ u (NormedSpace.normalize raw)‖ := by
  let ε := Real.sqrt τ
  have hε : 0 < ε := Real.sqrt_pos.2 hτ
  have hεsq : ε^2 = τ := Real.sq_sqrt hτ.le
  have hε' : ε < 1 := by nlinarith
  let c := (L^(k+1)) (section5_coordinate_ket j)
  obtain ⟨hc,ζ,hζ,hcζ⟩ :=
    section5_power_column_estimator hd L hL ε hε hε' k hiter j hmax u hu hgood
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcInv : 0 < ‖c‖⁻¹ := inv_pos.mpr hcpos
  have hdiff : abs (‖raw‖-‖c‖) ≤ ε/48*‖c‖ :=
    (abs_norm_sub_norm_le raw c).trans hraw
  have hrpos : 0 < ‖raw‖ := by
    have hh := (abs_le.mp hdiff).1
    nlinarith
  have hunit := NormedSpace.norm_normalize (norm_pos_iff.mp hrpos)
  refine ⟨hunit,?_⟩
  have hfirst : ‖NormedSpace.normalize raw - ‖c‖⁻¹ • raw‖ =
      ‖c‖⁻¹ * abs (‖raw‖-‖c‖) := by
    change ‖‖raw‖⁻¹ • raw - ‖c‖⁻¹ • raw‖ = _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      _ = |(‖raw‖⁻¹-‖c‖⁻¹)*‖raw‖| := by rw [abs_mul, abs_of_pos hrpos]
      _ = |-(‖c‖⁻¹*(‖raw‖-‖c‖))| := by
        congr 1
        rw [sub_mul, mul_sub, inv_mul_cancel₀ hcpos.ne', inv_mul_cancel₀ hrpos.ne']
        ring
      _ = _ := by rw [abs_neg,abs_mul,abs_of_pos hcInv]
  have hsecond : ‖‖c‖⁻¹ • raw - NormedSpace.normalize c‖ =
      ‖c‖⁻¹ * ‖raw-c‖ := by
    change ‖‖c‖⁻¹ • raw - ‖c‖⁻¹ • c‖ = _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hcInv]
  have hinv : ‖c‖⁻¹ * (ε/48 * ‖c‖) = ε/48 := by
    rw [mul_comm (ε/48) ‖c‖, ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
  have hround : ‖NormedSpace.normalize raw - NormedSpace.normalize c‖ ≤ ε/24 := by
    calc
      _ ≤ ‖NormedSpace.normalize raw - ‖c‖⁻¹ • raw‖ +
          ‖‖c‖⁻¹ • raw - NormedSpace.normalize c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε/48 + ε/48 := by
        rw [hfirst,hsecond,← hinv]
        exact add_le_add (mul_le_mul_of_nonneg_left hdiff hcInv.le)
          (mul_le_mul_of_nonneg_left hraw hcInv.le)
      _ = ε/24 := by ring
  let v := NormedSpace.normalize raw
  have hclose : ‖ζ • u - v‖ ≤ ε/12 := by
    rw [norm_sub_rev]
    have h := norm_sub_le_norm_sub_add_norm_sub v (NormedSpace.normalize c) (ζ • u)
    exact h.trans (by linarith only [hround,hcζ])
  have hzunit : ‖ζ • u‖ = 1 := by rw [norm_smul,hζ,hu,one_mul]
  have he := @norm_sub_mul_self ℂ _ _ _ _ (ζ • u) v
  rw [hzunit,show ‖v‖ = 1 from hunit] at he
  change ‖ζ • u-v‖ * ‖ζ • u-v‖ =
    1*1 - 2*(inner ℂ (ζ • u) v).re + 1*1 at he
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hclose 2
  have hre : 1-τ ≤ (inner ℂ (ζ • u) v).re := by nlinarith [hεsq]
  have hi := Complex.re_le_norm (inner ℂ (ζ • u) v)
  rw [inner_smul_left,norm_mul,show ‖(starRingEnd ℂ) ζ‖ = 1 by simpa using hζ,one_mul] at hi
  rw [inner_smul_left] at hre
  exact hre.trans hi

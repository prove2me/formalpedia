-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.rowd_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:44:10.351018+00:00
-- url     : https://prove2.me/submissions/aa75ff1b-29db-4ff2-8a0b-003a1918e63d

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_2a.hex_51.Thm_Formalism_MainNotions_TwistedPlaces_r_le_two_k
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_42.hex_24.Thm_Formalism_MainNotions_TwistedPlaces_log_x_ge_one
import Theorems.hex_9d.hex_e7.Thm_Formalism_MainNotions_TwistedPlaces_n_le
import Theorems.hex_aa.hex_c0.Thm_Formalism_MainNotions_TwistedPlaces_Lw_le
import Theorems.hex_4a.hex_87.Thm_Formalism_MainNotions_TwistedPlaces_Lw_pos
import Theorems.hex_70.hex_40.Thm_Formalism_MainNotions_TwistedPlaces_ratio_le_R_zero_sq
import Theorems.hex_2b.hex_9d.Thm_Formalism_MainNotions_TwistedPlaces_three_le_R_zero
import Theorems.hex_9f.hex_c9.Thm_Formalism_MainNotions_TwistedPlaces_n_eq_R_zero_mul_x_pow
import Theorems.hex_cc.hex_d0.Thm_Formalism_MainNotions_TwistedPlaces_logx_small
import Theorems.hex_57.hex_1f.Thm_Formalism_MainNotions_TwistedPlaces_o_small
import Theorems.hex_c2.hex_94.Thm_Formalism_MainNotions_TwistedPlaces_n_le_o_mul
import Theorems.hex_8b.hex_75.Thm_Formalism_MainNotions_TwistedPlaces_R0_add_one_le_two_pow_div_Lw
import Theorems.hex_a1.hex_1c.Thm_Formalism_MainNotions_TwistedPlaces_V_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6c.hex_c8.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_div_sq_mod_pm_one_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, 2 ≤ l ∧ Odd l ∧ ordH D l ≤ 4 * D.host.Lw) :
    (D.R.r : ℝ) * ∑ l ∈ T, Real.log l / (l : ℝ) ^ 2 ≤ 4 * D.R.m * large₂ L ^ 2 := by
  have hR := three_le_R_zero L hC P hPar hL
  have hM := Mst_ge D (V_le L hC P hPar hL) (by exact_mod_cast Lw_pos L hC P hPar hL)
  have hnL := R0_add_one_le_two_pow_div_Lw L hC P hPar hL
  have hRM : LevelStarExponents.R0 L ≤ (Mst D : ℝ) - 1 := by linarith
  have hsum := Sums.sum_log_div_sq_mod_pm_one_le T (Mst D) (LevelStarExponents.R0 L) hR hRM
  have hfil : T.filter (fun l : ℕ => 2 ≤ l ∧ (l % Mst D = 1 ∨ l % Mst D = Mst D - 1)) = T := by
    apply Finset.filter_true_of_mem
    intro l hl
    obtain ⟨h2, ho, hord⟩ := hT l hl
    exact ⟨h2, rowd_cong D l ho hord⟩
  rw [hfil] at hsum
  set R := LevelStarExponents.R0 L with hRdef
  set M := (Mst D : ℝ) with hMdef
  have hR0 : 0 < R := by linarith
  have hM0 : 0 < M := by linarith
  have hr0 : (0 : ℝ) ≤ D.R.r := by positivity
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hm := m_ge_one D
  have hm0 : (0 : ℝ) < D.R.m := by linarith
  have hR2 := ratio_le_R_zero_sq L hC P hPar hL
  have hkR : (D.R.k : ℝ) ≤ D.R.m * R ^ 2 := by
    rw [div_le_iff₀ hm0] at hR2; linarith [mul_comm (R ^ 2) (D.R.m : ℝ)]
  have hr2 : (D.R.r : ℝ) ≤ 2 * D.R.m * R ^ 2 := by
    have := r_le_two_k D; linarith
  have hLw0 := Lw_pos L hC P hPar hL
  have hxe : 0 < L.sc.x ^ L.sc.eps := Real.rpow_pos_of_pos (x_pos L) _
  have hn := n_eq_R_zero_mul_x_pow L hC P hPar hL
  obtain ⟨ho1, ho4⟩ := o_small L hC P hPar hL
  set o : ℝ := (D.R.o : ℝ) with hodef
  have hMn : (D.R.n : ℝ) ≤ o * (M * D.host.Lw) := by
    have hM' : ((2 ^ D.R.e : ℕ) : ℝ) / D.host.Lw ≤ M := hM
    rw [div_le_iff₀ hLw0] at hM'
    exact (n_le_o_mul L hC P hPar hL).trans (mul_le_mul_of_nonneg_left hM' (by linarith))

  have t1 : (D.R.r : ℝ) * (2 * Real.log R / R ^ 2) ≤ 4 * D.R.m * Real.log R := by
    have hR2pos : 0 < R ^ 2 := by positivity
    calc (D.R.r : ℝ) * (2 * Real.log R / R ^ 2) = 2 * Real.log R * ((D.R.r : ℝ) / R ^ 2) := by ring
      _ ≤ 2 * Real.log R * (2 * D.R.m) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [div_le_iff₀ hR2pos]; linarith
      _ = 4 * D.R.m * Real.log R := by ring

  have hrx : (D.R.r : ℝ) * L.sc.x ^ L.sc.eps ≤ 2 * D.R.m * R * (o * (M * D.host.Lw)) := by
    calc (D.R.r : ℝ) * L.sc.x ^ L.sc.eps ≤ 2 * D.R.m * R ^ 2 * L.sc.x ^ L.sc.eps :=
          mul_le_mul_of_nonneg_right hr2 hxe.le
      _ = 2 * D.R.m * R * (R * L.sc.x ^ L.sc.eps) := by ring
      _ = 2 * D.R.m * R * D.R.n := by rw [hn]
      _ ≤ 2 * D.R.m * R * (o * (M * D.host.Lw)) := mul_le_mul_of_nonneg_left hMn (by positivity)
  have hlR : Real.log R ≤ C * Real.log L.sc.x := by
    have hRn : R ≤ D.R.n := by
      rw [hn]
      have : 1 ≤ L.sc.x ^ L.sc.eps := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
      nlinarith
    have := Real.log_le_log hR0 (hRn.trans (n_le L hC P hPar hL))
    rwa [Real.log_rpow (x_pos L)] at this
  have hLw := Lw_le L hC P hPar hL
  have hlx := log_x_ge_one L hC P hPar hL
  have hlg := hL.lg
  have hA : Real.log R + 2 ≤ (C + 3) * (1 + Real.log L.sc.x) := by nlinarith
  have hB : (D.host.Lw : ℝ) ≤ (C + 3) * (1 + Real.log L.sc.x) := by nlinarith
  have hAB : (Real.log R + 2) * D.host.Lw ≤ L.sc.x ^ L.sc.eps := by
    calc (Real.log R + 2) * D.host.Lw ≤ ((C + 3) * (1 + Real.log L.sc.x)) * ((C + 3) * (1 + Real.log L.sc.x)) :=
          mul_le_mul hA hB hLw0.le (by positivity)
      _ = (C + 3) ^ 2 * (1 + Real.log L.sc.x) ^ 2 := by ring
      _ ≤ L.sc.x ^ L.sc.eps := hlg
  have t2 : (D.R.r : ℝ) * (2 * (Real.log R + 2) / (R * M)) ≤ 4 * D.R.m * o := by
    have hRM0 : 0 < R * M := by positivity
    have ho0 : 0 < o := by linarith
    rw [show (D.R.r : ℝ) * (2 * (Real.log R + 2) / (R * M)) =
      2 * (Real.log R + 2) * (D.R.r : ℝ) / (R * M) by ring, div_le_iff₀ hRM0]
    have h3 : (Real.log R + 2) * ((D.R.r : ℝ) * L.sc.x ^ L.sc.eps) ≤
        (Real.log R + 2) * (2 * D.R.m * R * (o * (M * D.host.Lw))) :=
      mul_le_mul_of_nonneg_left hrx (by linarith)
    have h4 : 2 * D.R.m * R * M * o * ((Real.log R + 2) * D.host.Lw) ≤ 2 * D.R.m * R * M * o * L.sc.x ^ L.sc.eps :=
      mul_le_mul_of_nonneg_left hAB (by positivity)
    have h5 : (Real.log R + 2) * (D.R.r : ℝ) * L.sc.x ^ L.sc.eps ≤ 2 * D.R.m * R * M * o * L.sc.x ^ L.sc.eps := by
      calc (Real.log R + 2) * (D.R.r : ℝ) * L.sc.x ^ L.sc.eps
          = (Real.log R + 2) * ((D.R.r : ℝ) * L.sc.x ^ L.sc.eps) := by ring
        _ ≤ (Real.log R + 2) * (2 * D.R.m * R * (o * (M * D.host.Lw))) := h3
        _ = 2 * D.R.m * R * M * o * ((Real.log R + 2) * D.host.Lw) := by ring
        _ ≤ 2 * D.R.m * R * M * o * L.sc.x ^ L.sc.eps := h4
    have h6 : (Real.log R + 2) * (D.R.r : ℝ) ≤ 2 * D.R.m * R * M * o := le_of_mul_le_mul_right h5 hxe
    calc 2 * (Real.log R + 2) * (D.R.r : ℝ) = 2 * ((Real.log R + 2) * (D.R.r : ℝ)) := by ring
      _ ≤ 2 * (2 * D.R.m * R * M * o) := by linarith
      _ = 4 * D.R.m * o * (R * M) := by ring
  have hsm : Real.log R ≤ large₂ L / 2 := by
    have := logx_small L hC P hPar hL
    have : large₂ L = L.sc.x ^ L.sc.eps := rfl
    nlinarith
  have hL1 := L_ge_one L
  have hL4 : 4 ≤ large₂ L := by
    have h9 : (9 : ℝ) ≤ (C + 3) ^ 2 := by nlinarith
    have h4 : (4 : ℝ) ≤ (1 + Real.log L.sc.x) ^ 2 := by nlinarith
    have : large₂ L = L.sc.x ^ L.sc.eps := rfl
    nlinarith
  calc (D.R.r : ℝ) * ∑ l ∈ T, Real.log l / (l : ℝ) ^ 2
      ≤ (D.R.r : ℝ) * (2 * Real.log R / R ^ 2 + 2 * (Real.log R + 2) / (R * M)) :=
        mul_le_mul_of_nonneg_left hsum hr0
    _ = (D.R.r : ℝ) * (2 * Real.log R / R ^ 2) + (D.R.r : ℝ) * (2 * (Real.log R + 2) / (R * M)) := by ring
    _ ≤ 4 * D.R.m * Real.log R + 4 * D.R.m * o := add_le_add t1 t2
    _ = 4 * D.R.m * (Real.log R + o) := by ring
    _ ≤ 4 * D.R.m * large₂ L ^ 2 := by
        have hoL : o ≤ large₂ L := by
          have : large₂ L = L.sc.x ^ L.sc.eps := rfl
          nlinarith
        have hq : Real.log R + o ≤ large₂ L ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hq (by positivity)
end Formalism.MainNotions.TwistedPlaces

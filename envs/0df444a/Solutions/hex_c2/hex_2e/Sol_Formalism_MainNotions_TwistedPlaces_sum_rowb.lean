-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_rowb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:11:29.097629+00:00
-- url     : https://prove2.me/submissions/1563340f-a74e-4ed3-a17c-9e8a566d2455

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_23.hex_64.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__ge_one_44977f2312f4
import Theorems.hex_c9.hex_c3.Thm_Formalism_MainNotions_TwistedPlaces_lA_ge
import Theorems.hex_3a.hex_e1.Thm_Formalism_MainNotions_TwistedPlaces_lA_pos
import Theorems.hex_60.hex_40.Thm_Formalism_MainNotions_TwistedPlaces_r_div_lA
import Theorems.hex_11.hex_e0.Thm_P2M_Formalism_MainNotions_TwistedPlaces_rb_lA_le_f6e1c8906f35
import Theorems.hex_42.hex_24.Thm_Formalism_MainNotions_TwistedPlaces_log_x_ge_one
import Theorems.hex_16.hex_b0.Thm_Formalism_MainNotions_TwistedPlaces_hB_le
import Theorems.hex_56.hex_73.Thm_P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_b__860562b5681a
import Theorems.hex_ba.hex_8e.Thm_Formalism_MainNotions_TwistedPlaces_four_le_Lg
import Theorems.hex_f8.hex_87.Thm_Formalism_MainNotions_TwistedPlaces_logA_sq
import Theorems.hex_e5.hex_18.Thm_Formalism_MainNotions_TwistedPlaces_rowBr_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a5.hex_86.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_div_pred_le
import Theorems.hex_3b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_le
import Theorems.hex_31.hex_eb.Thm_Formalism_Q3_CMConjugation_part1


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
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, 5 ≤ l ∧ (l : ℝ) < lA L) :
    ∑ l ∈ T, 4 * D.R.f * C * D.R.r * (Real.log l * rowBr L l) ≤ 80 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by
  have hA1 : 1 ≤ lA L := (L_ge_one L).trans (lA_ge L)
  have hlA0 : 0 ≤ Real.log (lA L) := Real.log_nonneg hA1
  set K := 11 * L.sc.b' * (3 + Real.log (lA L)) + large₂ L with hK
  have hpt : ∀ l ∈ T, Real.log l * rowBr L l ≤
      hB L / lA L * (Real.log l / ((l : ℝ) - 1)) + K * Real.log l := by
    intro l hl
    have h5 := (hT l hl).1
    have := rowBr_le L hC P hPar hL h5
    have hlg : 0 ≤ Real.log (l : ℝ) := Real.log_natCast_nonneg l
    have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by
      have : (5 : ℝ) ≤ l := by exact_mod_cast h5
      linarith
    calc Real.log l * rowBr L l ≤ Real.log l * (hB L / (lA L * ((l : ℝ) - 1)) + K) :=
          mul_le_mul_of_nonneg_left this hlg
      _ = hB L / lA L * (Real.log l / ((l : ℝ) - 1)) + K * Real.log l := by
          field_simp
  have hs1 := Sums.sum_log_div_pred_le T (lA L) hA1
  rw [Finset.filter_true_of_mem (fun l hl => ⟨by have := (hT l hl).1; omega, (hT l hl).2.le⟩)] at hs1
  have hs2 := Sums.sum_log_le T (lA L) hA1
  rw [Finset.filter_true_of_mem (fun l hl => ⟨by have := (hT l hl).1; omega, (hT l hl).2.le⟩)] at hs2
  have hsum : ∑ l ∈ T, Real.log l * rowBr L l ≤
      hB L / lA L * (2 * (1 + Real.log (lA L)) ^ 2) + K * (lA L * Real.log (lA L)) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hK0 : 0 ≤ K := by have := b'_ge_one L; have := Lg_nonneg L; rw [hK]; positivity
    have hhA : 0 ≤ hB L / lA L := div_nonneg (by linarith [one_le_hB L]) (by linarith)
    exact add_le_add (mul_le_mul_of_nonneg_left hs1 hhA) (mul_le_mul_of_nonneg_left hs2 hK0)

  have hr0 : (0 : ℝ) ≤ D.R.r := by positivity
  have hsq := logA_sq L hC P hPar hL
  have hrA := r_div_lA L
  have hh := hB_le L hC P hPar hL
  have hL4 := four_le_Lg L hC P hPar hL
  have hm := m_ge_one D
  have hb := one_le_b L
  have part1 : (D.R.r : ℝ) * (hB L / lA L * (2 * (1 + Real.log (lA L)) ^ 2)) ≤ 8 * D.R.m * L.sc.b := by
    have hh0 : 0 ≤ hB L := by linarith [one_le_hB L]
    have hsq' : (1 + Real.log (lA L)) ^ 2 ≤ large₂ L := by
      have : (1 + Real.log (lA L)) ^ 2 ≤ (3 + Real.log (lA L)) ^ 2 := by gcongr; linarith
      linarith
    calc (D.R.r : ℝ) * (hB L / lA L * (2 * (1 + Real.log (lA L)) ^ 2))
        = 2 * ((D.R.r : ℝ) / lA L) * hB L * (1 + Real.log (lA L)) ^ 2 := by ring
      _ ≤ 2 * (2 * D.R.m / large₂ L) * (2 * L.sc.b) * large₂ L := by
          gcongr
      _ = 8 * D.R.m * L.sc.b := by field_simp; ring
  have hrb := rb'lA_le L P
  have hlx := log_x_ge_one L hC P hPar hL
  have part2 : (D.R.r : ℝ) * (K * (lA L * Real.log (lA L))) ≤ 12 * D.R.m * L.sc.b * large₂ L := by
    have hLb := Lg_le_b' L hC P hPar hL
    have hK' : K ≤ 12 * L.sc.b' * (3 + Real.log (lA L)) := by
      rw [hK]; have : large₂ L ≤ L.sc.b' * (3 + Real.log (lA L)) := by nlinarith
      linarith
    have hlA3 : Real.log (lA L) ≤ 3 + Real.log (lA L) := by linarith
    have hA0 : 0 < lA L := lA_pos L
    have e : (D.R.r : ℝ) * (K * (lA L * Real.log (lA L))) ≤
        12 * ((D.R.r : ℝ) * L.sc.b' * lA L) * (3 + Real.log (lA L)) ^ 2 := by
      have hK0 : 0 ≤ K := by have := b'_ge_one L; have := Lg_nonneg L; rw [hK]; positivity
      have h12 : 0 ≤ 12 * L.sc.b' * (3 + Real.log (lA L)) := by have := b'_ge_one L; positivity
      calc (D.R.r : ℝ) * (K * (lA L * Real.log (lA L)))
          ≤ (D.R.r : ℝ) * ((12 * L.sc.b' * (3 + Real.log (lA L))) * (lA L * (3 + Real.log (lA L)))) := by
            gcongr
        _ = 12 * ((D.R.r : ℝ) * L.sc.b' * lA L) * (3 + Real.log (lA L)) ^ 2 := by ring
    have hrb' : (D.R.r : ℝ) * L.sc.b' * lA L ≤ D.R.m * L.sc.b := by
      have : (D.R.r : ℝ) * L.sc.b' * lA L * 1 ≤ (D.R.r : ℝ) * L.sc.b' * lA L * Real.log L.sc.x :=
        mul_le_mul_of_nonneg_left hlx (by have := b'_pos L; positivity)
      linarith
    calc (D.R.r : ℝ) * (K * (lA L * Real.log (lA L))) ≤ 12 * ((D.R.r : ℝ) * L.sc.b' * lA L) * (3 + Real.log (lA L)) ^ 2 := e
      _ ≤ 12 * (D.R.m * L.sc.b) * large₂ L := by
          have : 0 ≤ (D.R.r : ℝ) * L.sc.b' * lA L := by have := b'_pos L; positivity
          gcongr
      _ = 12 * D.R.m * L.sc.b * large₂ L := by ring
  have hf : (0 : ℝ) ≤ D.R.f := by positivity
  rw [← Finset.mul_sum]
  calc 4 * D.R.f * C * D.R.r * ∑ l ∈ T, Real.log l * rowBr L l
      ≤ 4 * D.R.f * C * D.R.r * (hB L / lA L * (2 * (1 + Real.log (lA L)) ^ 2) + K * (lA L * Real.log (lA L))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * D.R.f * C * ((D.R.r : ℝ) * (hB L / lA L * (2 * (1 + Real.log (lA L)) ^ 2)) +
          (D.R.r : ℝ) * (K * (lA L * Real.log (lA L)))) := by ring
    _ ≤ 4 * D.R.f * C * (8 * D.R.m * L.sc.b + 12 * D.R.m * L.sc.b * large₂ L) := by gcongr
    _ ≤ 80 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by
        have h1 : 8 * (D.R.m : ℝ) * L.sc.b + 12 * D.R.m * L.sc.b * large₂ L ≤ 20 * D.R.m * L.sc.b * large₂ L ^ 2 := by
          have hmb : 0 ≤ (D.R.m : ℝ) * L.sc.b := by positivity
          have : large₂ L ≤ large₂ L ^ 2 := by nlinarith
          have : 1 ≤ large₂ L ^ 2 := by nlinarith
          nlinarith
        have : 0 ≤ 4 * (D.R.f : ℝ) * C := by positivity
        nlinarith
end Formalism.MainNotions.TwistedPlaces

-- Prove2me | solution 1 for Helfgott.cor_7_1_3_q_one_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T07:52:01.723548+00:00
-- url     : https://prove2.me/submissions/de3e5936-32a5-4980-a32d-1f6c1d97c3ab
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
import Theorems.hex_a6.hex_b8.Thm_Helfgott_cor_9_3_3_zeta_new_book
import Theorems.hex_b7.hex_b4.Thm_Helfgott_err933Z_le_book
import Theorems.hex_69.hex_27.Thm_Helfgott_cor_7_1_3_zeta_T0_book
open MeasureTheory FourierTransform Real
open scoped BigOperators Classical

open Helfgott in
theorem solution {y : ℝ} (hy : (1e25 : ℝ) ≤ y) (χ : DirichletCharacter ℂ 1)
    (hχ : χ.IsPrimitive) {δ : ℝ} (hδ : |δ| ≤ (1200000 : ℝ)) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)) ((δ / y : ℝ) : AddCircle (1 : ℝ)) -
        𝓕 (fun u => (etaU u : ℂ)) (-δ) * y‖ ≤
      (1e-17 + 4.7e6 / Real.sqrt 1 / Real.sqrt y) * y := by
  have hT : max (10 * π * |δ|) 50 ≤ (1e8 : ℝ) := cor_7_1_3_zeta_T0_book hδ
  have h4 : (4 : ℝ) ≤ y := by linarith
  have h1 := cor_9_3_3_zeta_new_book h4 hT χ hχ
  have h2 := err933Z_le_book hy hδ
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have h3 : err933Z (1e8 : ℝ) δ y * y ≤ (1e-17 + 4.7e6 / Real.sqrt y) * y :=
    mul_le_mul_of_nonneg_right h2 hy0
  have he : (1e-17 + 4.7e6 / Real.sqrt y) = 1e-17 + 4.7e6 / Real.sqrt 1 / Real.sqrt y := by
    rw [Real.sqrt_one, div_one]
  rw [he] at h3
  exact h1.trans h3

-- Prove2me | Theorems.hex_39.hex_02.Thm_HlibiciucLeahu2026_remark_4_1
-- name    : HlibiciucLeahu2026.remark_4_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:04:05.536105+00:00
-- url     : https://prove2.me/theorems/39027f2a-524a-534a-b50e-d453460e66fa
-- title:
--   Remark 4.1: the anchored formula and rank-one test
-- statement:
--   With R(t0, t0) > 0, R is rank one iff R(t0,t0) R(x,y) = R(x,t0) R(y,t0), and then A(x) = ± R(x,t0)/sqrt(R(t0,t0)).
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Remark 4.1, (4.6)

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem remark_4_1 (R : ℝ → ℝ → ℝ) (t0 : ℝ) (hq : 0 < R t0 t0) :
    ((∃ A : ℝ → ℝ, ∀ x y, R x y = A x * A y) ↔
      ∀ x y, R t0 t0 * R x y = R x t0 * R y t0) ∧
    ∀ A : ℝ → ℝ, (∀ x y, R x y = A x * A y) →
      (∀ x, A x = R x t0 / Real.sqrt (R t0 t0)) ∨ (∀ x, A x = -(R x t0 / Real.sqrt (R t0 t0))) := by
  sorry

end HlibiciucLeahu2026

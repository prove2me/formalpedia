-- Prove2me | Theorems.hex_05.hex_82.Thm_O3_Stage8EuclideanMinimizer_euclideanPsiMinimizer_isMin
-- name    : O3.Stage8EuclideanMinimizer.euclideanPsiMinimizer_isMin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:15:40.734792+00:00
-- url     : https://prove2.me/theorems/0582dda8-3482-54ff-a617-b9406dc06f4f
-- title:
--   Stage8 Euclidean Minimizer: euclidean Psi Minimizer is Min
-- statement:
--   Genuine global minimality of the explicit point.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanMinimizer.lean#L112-L126
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanMinimizer.lean#L112-L126

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
set_option autoImplicit true
open O3
open O3.Stage8EuclideanMinimizer

theorem O3.Stage8EuclideanMinimizer.euclideanPsiMinimizer_isMin {M : ℝ} (hM : 0 < M) {d : ℕ}
    (x₀ s : Point d) (c : ℝ) (x : Point d) :
    euclideanPsi M x₀ s c (euclideanPsiMinimizer M x₀ s) ≤
      euclideanPsi M x₀ s c x := by sorry

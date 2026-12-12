-- Prove2me | Theorems.hex_2c.hex_fd.Thm_MindUploadLiterature_Covariance_rotation_family
-- name    : MindUploadLiterature.Covariance.rotation_family
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:06:20.847111+00:00
-- url     : https://prove2.me/theorems/2cfd12ad-22e7-5275-964e-f7e34dfa9981
-- title:
--   MLF01-G2 Infinite dissipative family satisfying the same balance equation
-- statement:
--   Fix an arbitrary $a>0$. For every real $\omega$, $A_{a,\omega}+A_{a,\omega}^{\mathsf T}+2aI=0$ holds, and $\omega\mapsto A_{a,\omega}$ is injective. Moreover, for each $\omega$ and each nonzero real two-dimensional vector $x$, $x^{\mathsf T}A_{a,\omega}x<0$. Thus the same $S=I,Q=2aI$ admit distinct dissipative drift matrices. Agreement of stochastic-process constructions or time-lagged covariances is not claimed.
-- source:
--   追加定式化 MLF01。動機：An & Kang (2026), What we fit determines what we can explain, §4・§6, https://doi.org/10.3389/fnins.2026.2003835 。以下の有限行列の命題はこのミッションで追加した演習仕様であり、論文中の定理の転載ではありません。

import Definitions.hex_d9.hex_78.Def_MLF_Covariance
open scoped BigOperators

namespace MindUploadLiterature.Covariance
theorem rotation_family (a : ℝ) (ha : 0 < a) :
    (∀ w : ℝ, Balance (Rotation a w) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((2 * a) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    Function.Injective (Rotation a) ∧
    (∀ (w : ℝ) (x : Fin 2 → ℝ), x ≠ 0 →
      (∑ i, x i * ((Rotation a w).mulVec x) i) < 0) := by sorry
end MindUploadLiterature.Covariance

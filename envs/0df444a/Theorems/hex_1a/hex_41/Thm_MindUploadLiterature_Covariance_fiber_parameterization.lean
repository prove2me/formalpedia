-- Prove2me | Theorems.hex_1a.hex_41.Thm_MindUploadLiterature_Covariance_fiber_parameterization
-- name    : MindUploadLiterature.Covariance.fiber_parameterization
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:06:09.475992+00:00
-- url     : https://prove2.me/theorems/1a41024a-cd93-5b15-a6da-b090557a1951
-- title:
--   MLF01-G1 Display of all solutions of the balance equation
-- statement:
--   Take arbitrary finite-dimensional symmetric real matrices $S,Q$, a real matrix $A$, and a real matrix $R$ satisfying $SR=RS=I$. The balance equation $AS+SA^{\mathsf T}+Q=0$ holds if and only if $A$ is represented as $A=(-Q/2+K)R$ for some skew-symmetric $K$. Here $R$ is an explicitly given inverse of $S$. Positive definiteness is not assumed; this is an algebraic display of all solutions.
-- source:
--   追加定式化 MLF01。動機：An & Kang (2026), What we fit determines what we can explain, §4・§6, https://doi.org/10.3389/fnins.2026.2003835 。以下の有限行列の命題はこのミッションで追加した演習仕様であり、論文中の定理の転載ではありません。

import Definitions.hex_d9.hex_78.Def_MLF_Covariance
open scoped BigOperators

namespace MindUploadLiterature.Covariance
theorem fiber_parameterization (n : ℕ) (A S Q R : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.transpose = S) (hQ : Q.transpose = Q)
    (hSR : S * R = 1) (hRS : R * S = 1) :
    Balance A S Q ↔ ∃ K : Matrix (Fin n) (Fin n) ℝ,
      K.transpose = -K ∧ A = ((-(1 / 2 : ℝ)) • Q + K) * R := by sorry
end MindUploadLiterature.Covariance

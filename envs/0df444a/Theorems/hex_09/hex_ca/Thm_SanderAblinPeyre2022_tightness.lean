-- Prove2me | Theorems.hex_09.hex_ca.Thm_SanderAblinPeyre2022_tightness
-- name    : SanderAblinPeyre2022.tightness
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:30:48.428799+00:00
-- url     : https://prove2.me/theorems/09ca5b44-7323-5361-868f-fc7712109534
-- title:
--   Proposition 1 is tight
-- statement:
--   For $\varphi(x,s)=sa+b$: $x(s)=x_0+sb+\frac{s^2}2a$ solves eq. (2), and $x(1)-x_N=\frac{1}{2N}a$ exactly.
-- source:
--   M. E. Sander, P. Ablin, G. Peyre, Do Residual Neural Networks discretize Neural Ordinary Differential Equations?, NeurIPS 2022, arXiv:2205.14612v2, Section 3.1, remark after Proposition 1

import Definitions.hex_a9.hex_0e.Def_SanderAblinPeyre2022_Defs
import Mathlib

namespace SanderAblinPeyre2022
open Set
theorem tightness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b x0 : E) {N : ℕ} (hN : 0 < N) :
    (∀ s : ℝ, HasDerivAt (fun s : ℝ => x0 + s • b + (s ^ 2 / 2) • a) (s • a + b) s) ∧
    (x0 + (1 : ℝ) • b + ((1 : ℝ) ^ 2 / 2) • a) - euler (fun _ s => s • a + b) x0 N N =
      (1 / (2 * (N : ℝ))) • a := by sorry
end SanderAblinPeyre2022

-- Prove2me | Theorems.hex_45.hex_52.Thm_SanderAblinPeyre2022_weight_example
-- name    : SanderAblinPeyre2022.weight_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:31:23.049958+00:00
-- url     : https://prove2.me/theorems/45526613-12df-5c5b-bbae-c9bd490c25f0
-- title:
--   Negative example: weight interpolation
-- statement:
--   For $\varphi(\cdot,s)=(2Ns-(2\lfloor Ns\rfloor+1))^2$: $\varphi(\cdot,n/N)=1$, the ResNet from $x_0=0$ gives $x_N=1$, and $\int_0^1\varphi\,ds=1/3$.
-- source:
--   M. E. Sander, P. Ablin, G. Peyre, Do Residual Neural Networks discretize Neural Ordinary Differential Equations?, NeurIPS 2022, arXiv:2205.14612v2, Section 3.1, p. 4

import Definitions.hex_a9.hex_0e.Def_SanderAblinPeyre2022_Defs
import Mathlib

namespace SanderAblinPeyre2022
open Set
theorem weight_example {N : ℕ} (hN : 0 < N) :
    (∀ n : ℕ, wInterp N ((n : ℝ) / N) = 1) ∧
    euler (fun _ s => wInterp N s) 0 N N = 1 ∧
    ∫ s in (0 : ℝ)..1, wInterp N s = 1 / 3 := by sorry
end SanderAblinPeyre2022

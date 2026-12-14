-- Prove2me | Theorems.hex_45.hex_8a.Thm_ExpProductFormula_eq_88
-- name    : ExpProductFormula.eq_88
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:37.999764+00:00
-- url     : https://prove2.me/theorems/458a5ce2-f32c-52b5-af5c-002607f5d28a
-- title:
--   Eq. (88): e^{xA} B e^{−xA} = e^{xδ_A} B
-- statement:
--   Let $\mathbb A$ be a complete normed algebra over $\Bbbk=\mathbb R$ or $\mathbb C$. For all $A,B\in\mathbb A$ and every scalar $x$, $e^{xA}Be^{-xA}=e^{x\delta_A}B$, where $e^{x\delta_A}$ is the exponential of the hyperoperator $x\delta_A$ in the Banach algebra of continuous linear maps on $\mathbb A$.
--
--   Differences from the source:
--   - generalization: c-numbers and operators (scalars unspecified) → elements of any complete normed algebra over 𝕜 = ℝ or ℂ (RCLike 𝕜), hyperoperators as continuous 𝕜-linear maps 𝔸 →L[𝕜] 𝔸; reason: specializes to real or complex matrices and bounded operators; x may be real or complex
--   - encoding: e^{xδ_A} as a formal series in δ_A → NormedSpace.exp in the Banach algebra 𝔸 →L[𝕜] 𝔸; reason: the series converges in operator norm; same value
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (88), p. 13

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open NormedSpace

namespace ExpProductFormula

/-- Eq. (88) (arXiv:math-ph/0506007v1, p. 13). Let `𝔸` be a complete normed algebra over
`𝕜 = ℝ` or `ℂ` and `δ_A = [A, ·]`. For all `A, B ∈ 𝔸` and every scalar `x`,
`e^{xA} B e^{−xA} = e^{xδ_A} B`, where `e^{xδ_A}` is the exponential of the hyperoperator
`xδ_A` in the Banach algebra `𝔸 →L[𝕜] 𝔸`. -/
theorem eq_88 {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) (x : 𝕜) :
    exp (x • A) * B * exp (-(x • A)) = (exp (x • ad 𝕜 A)) B := by sorry

end ExpProductFormula

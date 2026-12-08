-- Prove2me | Theorems.hex_02.hex_cc.Thm_RenyiCMI_lemma_38
-- name    : RenyiCMI.lemma_38
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:02.46956+00:00
-- url     : https://prove2.me/theorems/02ccacc8-5162-5a83-8e6e-e19bdb1befec
-- title:
--   Lemma 38: derivative of $\operatorname{Tr}Z(\alpha)^{f(\alpha)}$ for positive definite $C^1$ families (B.1)
-- statement:
--   Let $Z(\alpha)$ be positive definite operators and $f(\alpha)$ real, both continuously differentiable on $(0,\infty)$. Then for every $\alpha>0$ the derivative of $\operatorname{Tr}Z(\alpha)^{f(\alpha)}$ exists and
--   $$\frac{d}{d\alpha}\operatorname{Tr}Z(\alpha)^{f(\alpha)}=f'(\alpha)\operatorname{Tr}\{Z(\alpha)^{f(\alpha)}\log Z(\alpha)\}+f(\alpha)\operatorname{Tr}\{Z(\alpha)^{f(\alpha)-1}Z'(\alpha)\}.\qquad(B.1)$$
--
--   Differences from the source:
--   - encoding: Z(α) ∈ B(H)++ continuously differentiable as an operator-valued function → Z : ℝ → Matrix n n ℂ, PosDef for α > 0, ContDiffOn ℝ 1 of the entry function Matrix.of.symm ∘ Z on (0,∞); Z′ = Matrix.of (deriv …); reason: all norms on a finite-dimensional space are equivalent; entrywise C¹ is C¹
--   - encoding: the derivative of the (real) trace exists and equals (B.1) → HasDerivAt of α ↦ Re Tr gpow (Z α) (f α), with the real parts of the two traces of (B.1); reason: the traces are real for positive definite Z (Tr Z^{f−1}Z′ is real since Z′ is Hermitian); gpow is the ordinary power on positive definite Z
--   - encoding: traces that are real (traces of products of positive operators) → .trace.re; reason: the trace is real in every use; same value
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Lemma 38, p. 37 (PDF 37)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Lemma 38** (arXiv:1403.6102v6, p. 37, Eq. (B.1)). Let `Z(α)` be positive definite and `Z`, `f`
continuously differentiable on `(0,∞)`. Then `α ↦ Tr Z(α)^{f(α)}` is differentiable there with
derivative `f'(α) Tr{Z^{f} log Z} + f(α) Tr{Z^{f−1} Z'}`. -/
theorem lemma_38 {n : Type} [Fintype n] [DecidableEq n]
    (Z : ℝ → Matrix n n ℂ) (f : ℝ → ℝ) (hZ : ∀ α, 0 < α → (Z α).PosDef)
    (hZd : ContDiffOn ℝ 1 (fun α => Matrix.of.symm (Z α)) (Set.Ioi 0))
    (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) (α : ℝ) (hα : 0 < α) :
    HasDerivAt (fun a => (gpow (Z a) (f a)).trace.re)
      (deriv f α * (gpow (Z α) (f α) * mlog (Z α)).trace.re +
        f α * (gpow (Z α) (f α - 1) *
          Matrix.of (deriv (fun a => Matrix.of.symm (Z a)) α)).trace.re) α := by sorry

end RenyiCMI

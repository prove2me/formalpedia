-- Prove2me | Theorems.hex_1f.hex_6b.Thm_QMACollapse_eq_6
-- name    : QMACollapse.eq_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:00.095743+00:00
-- url     : https://prove2.me/theorems/1f6ba84f-2e1b-5b49-aa81-ae6b7772845e
-- title:
--   Eq. (6): averaging over the hidden strings, E 1[Valid_X(d)] = (1/T)·1[∀ i, d⁽¹⁾_i ≠ 0]
-- statement:
--   Fix $t\in\{0,1\}^{\log T}$, the server's message $d$ and all of the client's randomness except the strings $\{x_{i,1-t_i}\}_{i\in[\log T]}$. Averaging over independent uniform $x_{i,1-t_i}\in\{0,1\}^n$,
--   $$\mathop{\mathbb E}_{\{x_{i,1-t_i}\}_i}\mathbf 1_{\mathrm{Valid}_X(d)=1}=\frac1T\,\mathbf 1_{\forall i\in[\log T],\ d^{(1)}_i\ne0}.$$
--
--   Differences from the source:
--   - generalization: n = λ, T = poly(λ) (§3.1) → every n, λ and τ = log T (T = 2^τ); reason: the identity is combinatorial and does not use these relations
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Eq. (6), proof of Lemma 3.2, p. 13

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Eq. (6)** (proof of Lemma 3.2, p. 13). For fixed `t` and `d` and all other client randomness
fixed, averaging over the hidden strings `{x_{i,1−t_i}}_i`:
`E 1[Valid_X(d)] = (1/T) · 1[∀ i ∈ [log T], d⁽¹⁾_i ≠ 0]`, `T = 2^τ`. -/
theorem eq_6 (lam τ n : ℕ) (X : ClawRand lam τ n) (t : Basis τ) (d : Basis (τ * blockLen lam n)) :
    avg (fun z : Fin τ → Basis n => if ClawValid (replaceHidden X t z) d then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ τ)⁻¹ * (if NonzeroChecks (lam := lam) d then 1 else 0) := by sorry

end QMACollapse

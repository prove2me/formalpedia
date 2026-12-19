-- Prove2me | Theorems.hex_01.hex_35.Thm_ProperEqExtensive_Sec5_clf_gate_circuit
-- name    : ProperEqExtensive.Sec5.clf_gate_circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:25.238519+00:00
-- url     : https://prove2.me/theorems/0135e9b4-0bb3-5c67-b40d-b96d0a1aab6e
-- title:
--   Theorem 5.2: CLF gates are implementable by piecewise linear circuits
-- statement:
--   Conditional linear feasibility (CLF) gates can be implemented by piecewise linear arithmetic circuits (Theorem 5.2 of the source, a special case of Filos-Ratsikas et al. 2021).
--
--   Fix integers $m,n\ge0$, a rational matrix $A\in\mathbb Q^{m\times n}$ with rows $a_1,\dots,a_m$, and a rational radius $R>0$. The CLF gate with parameters $(A,R)$ takes $b,h\in\mathbb R^m$ and must output a solution of
--
--   $$
--   \text{find } x\in[-R,R]^n \quad\text{such that}\quad h_i>0\ \Longrightarrow\ a_i^\top x\le b_i\qquad(i=1,\dots,m), \tag{7}
--   $$
--
--   that is, $[h]^+\circ(Ax-b)\le 0$.
--
--   **Claim.** There is a well-formed arithmetic circuit
--
--   $$
--   F:\ \mathbb R^m\times\mathbb R^m\times[0,1]^n\to\mathbb R^n\times[0,1]^n,\qquad (b,h,\alpha)\mapsto (x,\alpha'),
--   $$
--
--   with $2m+n$ inputs, $2n$ outputs and at most $7(m+1)(n+1)$ gates, using only $+,-,\max,\min$, rational constants and multiplications by rational constants (it is **piecewise linear**). It has the following properties for every input $(b,h,\alpha)$:
--
--   1. the auxiliary output $\alpha'$ always lies in $[0,1]^n$;
--   2. if system (7) is feasible and $F(b,h,\alpha)=(x,\alpha)$, i.e. $\alpha'=\alpha$, then $x$ is a solution of (7): $|x_l|\le R$ for all $l$, and $a_i^\top x\le b_i$ whenever $h_i>0$.
--
--   If (7) is infeasible, the output may be arbitrary. CLF gates can therefore be used freely inside circuits for FIXP and PPAD membership proofs: a fixed point of the surrounding circuit fixes the auxiliary variables $\alpha$, and then the gate's output is a valid solution. The source uses this for the best-response system (4) in Lemma 5.4.
--
--   **Formalization Note** Inputs $0,\dots,m-1$ carry $b$, inputs $m,\dots,2m-1$ carry $h$ and inputs $2m,\dots,2m+n-1$ carry $\alpha$; outputs $0,\dots,n-1$ are $x$ and outputs $n,\dots,2n-1$ are $\alpha'$. The source's "constructed in time $\mathrm{poly}(m,n,\mathrm{size}(A),\mathrm{size}(R))$" is represented by the explicit gate bound $7(m+1)(n+1)$ (each constant is an entry of $A$ divided by $2R$, or one of $0,1,-1,-R,2R$).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5, p. 13 (PDF p. 15), Definition 5.1 (CLF gate, system (7)) and Theorem 5.2 (Filos-Ratsikas, Hansen, Høgh, Hollender, FOCS 2021).

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem clf_gate_circuit (m n : ℕ) (A : Fin m → Fin n → ℚ) (R : ℚ) (hR : 0 < R) :
    ∃ C : Circuit, C.HasShape (2 * m + n) (n + n) ∧ C.IsPL ∧
      C.gates.length ≤ 7 * (m + 1) * (n + 1) ∧
      ∀ inp : ℕ → ℝ,
        (∀ l : Fin n, C.outVal inp (n + l) ∈ Set.Icc (0 : ℝ) 1) ∧
        ((∃ y : Fin n → ℝ, (∀ l, |y l| ≤ R) ∧
            ∀ i : Fin m, 0 < inp (m + i) → ∑ l, (A i l : ℝ) * y l ≤ inp i) →
          (∀ l : Fin n, C.outVal inp (n + l) = inp (2 * m + l)) →
          (∀ l : Fin n, |C.outVal inp l| ≤ R) ∧
            ∀ i : Fin m, 0 < inp (m + i) → ∑ l, (A i l : ℝ) * C.outVal inp l ≤ inp i) := by
  sorry

end ProperEqExtensive.Sec5

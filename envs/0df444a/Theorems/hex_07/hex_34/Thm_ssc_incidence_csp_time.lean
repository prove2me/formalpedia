-- Prove2me | Theorems.hex_07.hex_34.Thm_ssc_incidence_csp_time
-- name    : ssc_incidence_csp_time
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:08.033329+00:00
-- url     : https://prove2.me/theorems/0734c451-b827-517c-b272-e4a4b9b84e88
-- title:
--   Turing-machine resource bound for the bounded-occurrence CSP tensor reduction
-- statement:
--   Assume the Turing-machine theorem for Boolean tensor contraction. On an incidence-encoded CSP with variable degree at most four and the specified constraint arity, the same finite-state machine returns a fixed-length binary integer that is nonzero exactly for satisfiable instances. The transition bound is $2^{O(n/\sqrt{\log n})}$ times a polynomial in $n$ and the input length, and tape space is polynomial. This theorem explicitly takes the contraction theorem as a premise.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem 2.2 restricted to bounded occurrence; Appendix A, p. 18

import Definitions.hex_26.hex_99.Def_SscCsp

theorem ssc_incidence_csp_time (A : ℕ) (tensor : Ssc.TensorSolver A) :
    ∃ (q : ℕ) (M : Ssc.Machine q) (c d : ℕ), 0 < c ∧
      ∀ (n p e : ℕ) (I : Ssc.IncidenceCsp n p e), 16 ≤ n → e+1 ≤ A*n → n+p ≤ A*n →
        (∀ v, (Ssc.leftEdges (Ssc.incidenceNetwork I) v).length ≤ 4) →
        (∀ j, (Ssc.rightEdges (Ssc.incidenceNetwork I) j).length ≤ ⌈(n:ℝ)^(9/10:ℝ)⌉₊) →
        let input := Ssc.encodeCsp I
        ∃ t : ℕ, Ssc.HaltsUsing M input
          (fun bits => bits.length = e+1 ∧ (Ssc.CspSat I ↔ Ssc.bitsValue bits ≠ 0))
          t ((n+input.length+2)^d) ∧
          (t:ℝ) ≤ (2:ℝ)^((c:ℝ)*Ssc.cspExponent n) * ((n+input.length+2:ℕ):ℝ)^d := by sorry

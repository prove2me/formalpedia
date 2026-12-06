-- Prove2me | Theorems.hex_46.hex_c1.Thm_ssc_csp_decision_time
-- name    : ssc_csp_decision_time
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:06.987523+00:00
-- url     : https://prove2.me/theorems/46c1e2a1-81ca-53d4-8bd2-33a0487ca1ca
-- title:
--   A deterministic Turing machine decides bounded-occurrence CSP from Boolean contraction
-- statement:
--   Assume the stated Turing-machine contraction bound. For the CSPs used by both reductions, one uniform TM outputs one Boolean decision bit. In addition to the contraction cost it uses at most $e+6$ extra transitions and $e+2$ extra tape cells for $e$ occurrences. This includes decoding the binary residue on the tape.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem 2.2 and Appendix A, bounded occurrence, p. 18

import Definitions.hex_26.hex_99.Def_SscCsp

theorem ssc_csp_decision_time (A : ℕ) (tensor : Ssc.TensorSolver A) :
    ∃ (q : ℕ) (M : Ssc.Machine q) (c d : ℕ), 0 < c ∧
      ∀ (n p e : ℕ) (I : Ssc.IncidenceCsp n p e), 16 ≤ n → e+1 ≤ A*n → n+p ≤ A*n →
        (∀ v, (Ssc.leftEdges (Ssc.incidenceNetwork I) v).length ≤ 4) →
        (∀ j, (Ssc.rightEdges (Ssc.incidenceNetwork I) j).length ≤ ⌈(n:ℝ)^(9/10:ℝ)⌉₊) →
        let input := Ssc.encodeCsp I
        ∃ t : ℕ, Ssc.HaltsUsing M input
          (fun bits => (bits = [true] ∧ Ssc.CspSat I) ∨ (bits = [false] ∧ ¬ Ssc.CspSat I))
          t ((n+input.length+2)^d + e+2) ∧
          (t:ℝ) ≤ (2:ℝ)^((c:ℝ)*Ssc.cspExponent n) * ((n+input.length+2:ℕ):ℝ)^d + e+6 := by sorry

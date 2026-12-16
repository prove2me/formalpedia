-- Prove2me | Theorems.hex_46.hex_23.Thm_DenserPlanarSC_compare_logstar
-- name    : DenserPlanarSC.compare_logstar
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:26:05.790356+00:00
-- url     : https://prove2.me/theorems/4623c290-3748-5be3-a239-c51eaee2a015
-- title:
--   Constant comparison with iterated-logarithmic clean workspace
-- statement:
--   Comparison with a classical constant $c$ acts by $(x,z)\mapsto(x,z\oplus [x<c])$ on an $n$-bit little-endian word and a final target bit.
--
--   Prove that for all $n,c$ with $1\le c<2^n$, comparison admits a circuit with $\log_2^* n$ clean ancillae, zero dirty ancillae and at most $3n$ Toffoli gates. Here $\log_2^* n$ is the least number of iterations of the real base-two logarithm needed to reach a value at most one.
--
--   All circuits must work on every input, with little-endian words. Clean ancillae begin and end at zero. Dirty ancillae must be restored for every initial assignment. Allowed gates are NOT, CNOT, Toffoli and measurement-based AND uncomputation with its exact AND precondition. Only Toffolis count.
-- source:
--   Auxiliary problem for Low et al., A Denser Planar Surface Code, arXiv:2605.30455v1, Appendix E.1, Lemma 9, p. 89.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

theorem compare_logstar :
    ∀ n c : ℕ, 1 ≤ c → c < 2 ^ n →
      Realizable (n + 1) (logStar n) 0 (fun _ => True) (compareMap n c)
        (fun t => t ≤ 3 * n) := by sorry

end DenserPlanarSC

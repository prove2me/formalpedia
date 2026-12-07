-- Prove2me | Theorems.hex_41.hex_cf.Thm_ConstOverheadCompile_Main_Supplement_proposition_14
-- name    : ConstOverheadCompile.Main.Supplement.proposition_14
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:40:21.151508+00:00
-- url     : https://prove2.me/theorems/41cfc5fe-028d-5d3b-816a-b212bf4f3414
-- title:
--   Proposition 14 — superlinear expected cost of preparing a hard equatorial product state
-- statement:
--   Let f be super-polynomial. For every C > 0 and every sufficiently large n there are n angles in [0,1] radians such that preparing the product of R(θⱼ)|+⟩ to trace distance at most 1/f(n) requires more than Cn unitary gates in expectation. The target may depend on C and n, and is fixed before the approximating circuit is chosen.
--
--   The circuit can adapt to computational-basis measurements, use any number of clean ancillas, and discard them at the end. Its expected cost is computed on the all-zero input by weighting the gate count with the Born probabilities of the measurement branches. The single-axis target family and the eventually-for-each-C quantifiers come from the packing argument, and the paragraph following that argument gives the expected-cost conclusion. The inequality divides the platform's full trace norm by two.
-- source:
--   Chenyi Zhang, Xinyu Tan, Robin Kothari, David Gosset and Craig Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397, SHA-256 b848604016de1821f5f693c59f328e0b2a9e535bca0b37bb664e6f40dbe3681f. Proposition 14, Appendix A, pp. 16–17, including the expected gate count paragraph on p. 17.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

/-- Proposition 14 and its expected-cost extension, pp. 16–17. For each linear budget, at
every sufficiently large dimension there is a hard product of equatorial qubits, with angles in
[0,1] radians. The input is all zeros, including all ancillas. Standard trace distance is half
the trace norm used by WildeQIT.traceDist. -/
theorem proposition_14 (f : ℕ → ℝ)
    (hf : ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ k ≤ f n) :
    ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ θ : Fin n → ℝ, (∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ (a : ℕ) (A : AdaptiveCircuit CliffordT (n + a)),
          WildeQIT.traceDist (A.dataChannelRef 1 (zeroDataDM n)) (equatorialProductDM θ) / 2
              ≤ 1 / f n →
            C * (n : ℝ) < A.expectedCountIn Set.univ (zeroInputDM (n + a)) := by sorry

end ConstOverheadCompile.Main.Supplement

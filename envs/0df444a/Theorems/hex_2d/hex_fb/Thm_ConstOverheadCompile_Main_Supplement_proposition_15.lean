-- Prove2me | Theorems.hex_2d.hex_fb.Thm_ConstOverheadCompile_Main_Supplement_proposition_15
-- name    : ConstOverheadCompile.Main.Supplement.proposition_15
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:40:33.274707+00:00
-- url     : https://prove2.me/theorems/2dfb1b1f-bc94-534e-8cc8-9fef73fd4f55
-- title:
--   Proposition 15 — logarithmic expected T-count for a hard dyadic rotation
-- statement:
--   There are absolute c, ε₀ > 0 such that for every 0 < ε < ε₀ one can choose j ≥ 1 with the following property. Every adaptive Clifford+T circuit approximating R(π/2ʲ) to diamond distance ε consumes at least c log(1/ε) T gates in expectation on every input density operator of the data qubit. The choice of j depends only on ε. The expectation is over the circuit's measurement outcomes with the data input fixed and all ancillary qubits initially zero.
--
--   The free generators H, S and CNOT implement arbitrary Cliffords and prepare stabilizer ancillas. On the compiled data channel the ancillas are traced out. DiamondClose bounds the full diamond norm, hence the tolerance 2ε for the paper's half-norm distance. The input quantifier follows BCHK20, Definition 5.1 and Theorem 5.2, used by the proof on page 17.
-- source:
--   Chenyi Zhang, Xinyu Tan, Robin Kothari, David Gosset and Craig Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397, SHA-256 b848604016de1821f5f693c59f328e0b2a9e535bca0b37bb664e6f40dbe3681f. Appendix A, Proposition 15 and proof, p. 17, Eqs. (68)–(70). Beverland, Campbell, Howard and Kliuchnikov, Definition 5.1 and Theorem 5.2.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

/-- Proposition 15, p.17. One hard dyadic rotation works against all approximating circuits,
with a Born-weighted lower bound on the expected T-count for every single-qubit data input.
DiamondClose uses the full norm, so the paper's diamond distance ε is encoded by 2ε. -/
theorem proposition_15 :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ j : ℕ, 1 ≤ j ∧ ∀ (a : ℕ) (A : AdaptiveCircuit CliffordTS (1 + a)),
          DiamondClose A.dataChannelRef (rotCircuit (Real.pi / 2 ^ j)).channelRef (2 * ε) →
            ∀ ρ : Matrix (Qubits 1) (Qubits 1) ℂ, WildeQIT.IsDensityOperator ρ →
              c * Real.log (1 / ε) ≤ A.expectedCountIn {tGate} (appendZeroDM a ρ) := by sorry

end ConstOverheadCompile.Main.Supplement

-- Prove2me | Theorems.hex_07.hex_d4.Thm_ConstOverheadCompile_Main_Supplement_theorem_2_ancilla_bound
-- name    : ConstOverheadCompile.Main.Supplement.theorem_2_ancilla_bound
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:39:21.144007+00:00
-- url     : https://prove2.me/theorems/07d4e72c-5ea2-5e32-b38d-64c134dd33a2
-- title:
--   Theorem 2 companion, p. 3 — simultaneous gate and ancilla bounds
-- statement:
--   For $G\ge1$ and $0<\epsilon\le1$, every adaptive dyadic circuit with at most $G$ unitary gates per branch admits one adaptive $\{H,T,\mathrm{CNOT}\}$ implementation with diamond error at most $\epsilon$, worst-case gate count $O(G+\log(1/\epsilon))$, and at most $O(\log(2G/\epsilon))$ ancillary qubits in total. All ancillas start in zero and are traced out at the end. The factor 2 inside the logarithm handles $G=1,\epsilon=1$. The statement concerns the page 3 space refinement of Theorem 2.
-- source:
--   Zhang, Tan, Kothari, Gosset and Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/397.pdf §1, p. 3, first two paragraphs following Theorem 2.

import Mathlib
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

theorem theorem_2_ancilla_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n G : ℕ), 1 ≤ G → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ A : AdaptiveCircuit dyadicGates n, A.maxGates ≤ G →
        ∃ (a : ℕ) (B : AdaptiveCircuit CliffordT (n + a)),
          (B.maxGates : ℝ) ≤ C * ((G : ℝ) + Real.log (1 / ε)) ∧
          (a : ℝ) ≤ C * Real.log (2 * (G : ℝ) / ε) ∧
          DiamondClose B.dataChannelRef A.channelRef ε := by sorry

end ConstOverheadCompile.Main.Supplement

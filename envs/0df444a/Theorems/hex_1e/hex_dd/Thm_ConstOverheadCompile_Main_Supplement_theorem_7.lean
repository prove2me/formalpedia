-- Prove2me | Theorems.hex_1e.hex_dd.Thm_ConstOverheadCompile_Main_Supplement_theorem_7
-- name    : ConstOverheadCompile.Main.Supplement.theorem_7
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:39:05.927897+00:00
-- url     : https://prove2.me/theorems/1edd4dcb-474f-5286-886e-4d1780308a63
-- title:
--   Theorem 7 — linear-size compilation at inverse-square-root error
-- statement:
--   Every adaptive source circuit with at most $G\ge1$ arbitrary one- or two-qubit gates on each branch admits an adaptive $\{H,T,\mathrm{CNOT}\}$ implementation with at most $CG$ gates on each branch and diamond error $1/\sqrt G$. The constant is independent of the input circuit and width.
--
--   This is a specialization of the published Theorem 1 at $K=1$, $c=1/2$. With the import shown below, the proof body closes this exact draft statement in Lean 4.33.1.
--
--   ~~~lean
--   import Theorems.Thm_ConstOverheadCompile_Main_theorem_1
--   ~~~
--
--   ~~~lean
--   by
--     simpa only [Real.sqrt_eq_rpow, one_mul] using
--       (ConstOverheadCompile.Main.theorem_1 1 (1 / 2) (by norm_num) (by norm_num))
--   ~~~
-- source:
--   Zhang, Tan, Kothari, Gosset and Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/397.pdf §3, p. 9, Eq. (22), as a corollary of Theorem 1, p. 2.

import Mathlib
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

theorem theorem_7 :
    ∃ C : ℝ, ∀ n G : ℕ, 1 ≤ G → ∀ A : AdaptiveCircuit ArbGates n, A.maxGates ≤ G →
      ∃ (a : ℕ) (B : AdaptiveCircuit CliffordT (n + a)),
        (B.maxGates : ℝ) ≤ C * G ∧
        DiamondClose B.dataChannelRef A.channelRef (1 / Real.sqrt (G : ℝ)) := by sorry

end ConstOverheadCompile.Main.Supplement

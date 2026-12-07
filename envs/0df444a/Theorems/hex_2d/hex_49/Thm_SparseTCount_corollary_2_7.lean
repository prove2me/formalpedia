-- Prove2me | Theorems.hex_2d.hex_49.Thm_SparseTCount_corollary_2_7
-- name    : SparseTCount.corollary_2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:21.57457+00:00
-- url     : https://prove2.me/theorems/2d49baa2-876b-5902-abb4-5eb5a148180b
-- title:
--   Corollary 2.7 — dense QROM with $O(\min\{2^n,\sqrt{2^nm}\})$ T gates
-- statement:
--   There is an absolute constant $C$ such that for all $n,m$ and every data vector $d:\{0,1\}^n\to\{0,1\}^m$ the QROM $O_d$ has an exact implementation by a unitary Clifford+T circuit with $a$ clean ancillas,
--   $$W|x\rangle|0^m\rangle|0^a\rangle=|x\rangle|d_x\rangle|0^a\rangle\quad(x\in\{0,1\}^n),$$
--   whose T count is at most
--   $$C\min\{2^n,\sqrt{2^nm}\}.$$
--
--   This dense bound is the building block of every sparse construction in the paper.
--
--   Differences from the source:
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
--   - encoding: addresses x ∈ {0,1}^n, data d_x ∈ {0,1}^m, registers |x⟩|z⟩|0^a⟩ → Qubits n = Fin n → Bool; the basis state reg3 x z w = Fin.append (Fin.append x z) w on n + m + a wires; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Corollary 2.7, p. 12

import Mathlib
import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM

namespace SparseTCount

open QAlgorithms

/-- Corollary 2.7 (arXiv:2607.28260v2, p. 12). Given an `n`-bit address and `m`-bit data values,
the dense QROM `O_d` can be implemented exactly by a unitary Clifford+T circuit (with clean
ancillas) using `O(min{2^n, √(2^n m)})` T gates, with an absolute constant. -/
theorem corollary_2_7 :
    ∃ C : ℝ, ∀ (n m : ℕ) (d : DataVec n m),
      ∃ (a : ℕ) (W : UCircuit (n + m + a)), IsExactQROMCircuit W d Set.univ ∧
        (tCount W : ℝ) ≤ C * min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * m)) := by sorry

end SparseTCount

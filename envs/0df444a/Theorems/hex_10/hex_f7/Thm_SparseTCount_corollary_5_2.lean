-- Prove2me | Theorems.hex_10.hex_f7.Thm_SparseTCount_corollary_5_2
-- name    : SparseTCount.corollary_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:35.556692+00:00
-- url     : https://prove2.me/theorems/10f72e3a-8df1-59e3-88e3-9b115a4d8261
-- title:
--   Corollary 5.2 — dense QROM needs $\Omega(\min\{2^n,\sqrt{2^nm}\})$ expected T gates
-- statement:
--   There is an absolute constant $c>0$ such that for all $n\ge2$, $m\ge2$ and every $\varepsilon<1/128$ there is a data vector $d:\{0,1\}^n\to\{0,1\}^m$ such that every adaptive QROM implementation $\mathcal A$ of $d$ with error $\varepsilon$ (Definition 2.9) satisfies
--   $$T_{\mathcal H}(\mathcal A)\ \ge\ c\min\{2^n,\sqrt{2^nm}\}.$$
--
--   This matches Corollary 2.7.
--
--   Differences from the source:
--   - reading: 'the adaptive T count lower bound is Ω(min{2^n, √(2^n m)})' → ∃ c > 0 absolute; for the stated n, m, ε there is a hard d such that every adaptive implementation of d (any ancillas, any measurements) has T_H ≥ c·min{2^n, √(2^n m)}; reason: worst-case lower bound over tables (Table 1 caption)
--   - encoding: ‖E_d|_H − Φ_d‖_⋄ ≤ ε with ‖M‖_⋄ = sup_{k≥1} sup_{X≠0} ‖(M ⊗ I_k)(X)‖₁/‖X‖₁ (pp. 9, 12–13) → for every k ≥ 1 and every X supported on ℂ^k ⊗ H: ‖(id_k ⊗ E)(X) − (id_k ⊗ Φ)(X)‖₁ ≤ ε ‖X‖₁, Φ(X) = V X V† with V the partial isometry |x⟩|0^m⟩|0^a⟩ ↦ |x⟩|d_x⟩|0^a⟩; reason: the universal form of 'sup ≤ ε'; on operators supported on H, O_d X O_d† = V X V† for every unitary extension O_d; the reference system is written first, which does not change trace norms
--   - encoding: T_H(A) = sup_{ρ ∈ D(H)} T_ρ(A) (p. 10) → expTOn A B = sSup of the expected T counts over density operators ρ with P_H ρ = ρ; reason: the set is nonempty and bounded above by the worst-case T count of the finite tree, so sSup is the supremum
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
--   - encoding: addresses x ∈ {0,1}^n, data d_x ∈ {0,1}^m, registers |x⟩|z⟩|0^a⟩ → Qubits n = Fin n → Bool; the basis state reg3 x z w = Fin.append (Fin.append x z) w on n + m + a wires; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Corollary 5.2, p. 38

import Mathlib
import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM

namespace SparseTCount

open QAlgorithms

/-- Corollary 5.2 (arXiv:2607.28260v2, p. 38). There is an absolute constant `c > 0` such that for
`n ≥ 2`, `m ≥ 2` and `ε < 1/128` some data vector `d` forces every adaptive (dense) QROM
implementation of `d` with error `ε` to have expected T count, maximized over inputs in `H`, at
least `c min{2^n, √(2^n m)}`. -/
theorem corollary_5_2 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n m : ℕ, 2 ≤ n → 2 ≤ m → ∀ ε : ℝ, ε < 1 / 128 →
        ∃ d : DataVec n m,
          ∀ (a : ℕ) (A : ACircuit (n + m + a)), IsAdaptiveQROM A d Set.univ ε →
            c * min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * m)) ≤
              expTOn A (qromInputs (m := m) (a := a) Set.univ) := by sorry

end SparseTCount

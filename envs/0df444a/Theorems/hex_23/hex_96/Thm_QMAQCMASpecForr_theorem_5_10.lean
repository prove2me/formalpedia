-- Prove2me | Theorems.hex_23.hex_96.Thm_QMAQCMASpecForr_theorem_5_10
-- name    : QMAQCMASpecForr.theorem_5_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:56.579903+00:00
-- url     : https://prove2.me/theorems/2396b0e0-f047-5748-be8c-4228450d743a
-- title:
--   Theorem 5.10 (p. 26): spectral Forrelation α vs β has an O(1/(α−β)²)-query verifier with an n-qubit witness
-- statement:
--   There is an absolute constant $C$ such that for every $n$ and all $\alpha>\beta$ there is a quantum query algorithm with an $n$-qubit quantum witness making at most $C/(\alpha-\beta)^2$ queries to oracles $S,U:\{0,1\}^n\to\{0,1\}$ that accepts with probability at least $2/3$ for some witness if $(S,U)$ are at least $\alpha$-spectrally Forrelated and with probability at most $1/3$ for every witness if they are at most $\beta$-spectrally Forrelated.
--
--   Differences from the source:
--   - reading: O(1/(alpha - beta)^2) → at most C * 1/(alpha - beta)^2 with one absolute constant C, ln x replaced by max(1, ln x); reason: Section 5.1 defines O(.) for one-variable functions only; the constant must not depend on the other parameters (it is applied uniformly in the proofs)
--   - encoding: quantum query algorithm over a fixed universal gate set on qubits (Definitions 5.1-5.2), output qubit measured → arbitrary unitaries V_0..V_T on C^{{0,1} x {0,1}^n x W} for a finite workspace W, interleaved with labelled phase-oracle gates; the output qubit is the query bit b; reason: p. 23 places no restriction on the interleaved unitaries; a finite workspace embeds into qubits; measuring a fixed qubit is the same up to a swap
--   - encoding: oracles S, U : {0,1}^n -> {0,1} → their sets of 1-inputs (Finset); reason: Remark 5.8
-- source:
--   arXiv:2511.09551v2, Theorem 5.10, p. 26

import Mathlib
import Definitions.hex_61.hex_ef.Def_QMAQCMASpecForr_QueryModel

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Theorem 5.10 (QMA containment)** (arXiv:2511.09551v2, p. 26). There is an absolute constant
`C` such that for every `n` and all `α > β` there is a quantum query algorithm with an `n`-qubit
quantum witness making at most `C/(α − β)²` queries to the oracles `S, U : {0,1}^n → {0,1}` that
accepts with probability at least `2/3` (for some witness) if they are at least `α`-spectrally
Forrelated and with probability at most `1/3` (for every witness) if they are at most
`β`-spectrally Forrelated. -/
theorem theorem_5_10 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (α β : ℝ), β < α →
      ∃ (Anc : Type) (_ : Fintype Anc) (_ : DecidableEq Anc) (_ : Inhabited Anc)
        (A : QAlg n (Cube n × Anc)), (A.T : ℝ) ≤ C / (α - β) ^ 2 ∧
        ∀ S U : Finset (Cube n),
          (α ≤ SF S U → ∃ φ : Cube n → ℂ, vnorm φ = 1 ∧
              (2 : ℝ) / 3 ≤ acceptProb A (memF S) (memF U) (initWit φ)) ∧
          (SF S U ≤ β → ∀ φ : Cube n → ℂ, vnorm φ = 1 →
              acceptProb A (memF S) (memF U) (initWit φ) ≤ (1 : ℝ) / 3) := by sorry

end QMAQCMASpecForr

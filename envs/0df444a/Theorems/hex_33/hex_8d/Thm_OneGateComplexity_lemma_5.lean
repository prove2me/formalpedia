-- Prove2me | Theorems.hex_33.hex_8d.Thm_OneGateComplexity_lemma_5
-- name    : OneGateComplexity.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:02.493987+00:00
-- url     : https://prove2.me/theorems/338dd7f6-8c10-5633-9b59-6febb2f41d9e
-- title:
--   Lemma 5 — exponential moment of an active segment's covariance sum, given the past blocks
-- statement:
--   Block model with $C_{\mathrm{mix}}$ satisfying (4.10), $R\ge1$ blocks and a choice of $P_e$. There is an absolute $\alpha_0>0$ such that for $\lambda=\alpha n$ with $0<\alpha\le\alpha_0$, for every active segment $r$ ($0\le r<R$) with $H^{\mathrm{raw}}_r=\sum_{j\in\text{segment }r}C_j$,
--   $$\mathbb E\big[e^{\lambda H^{\mathrm{raw}}_r}-I\ \big|\ \text{past blocks}\big]\preceq\frac{16\lambda d}{D}I\qquad(4.13)$$
--   almost surely. The past blocks are the gates of blocks $0,\dots,r-1$; they do not include the mixing segment immediately preceding segment $r$.
--
--   Differences from the source:
--   - reading: λ = αn with α > 0 sufficiently small (absolute) → ∃ α₀ > 0 ∀ α ∈ (0, α₀]; reason: standard reading of 'sufficiently small'; α₀ is uniform in n, R, r and the choice of P_e
--   - generalization: C_mix the constant of Lemma 4 → every C_mix ∈ ℕ satisfying (4.10) (hypothesis MixingBound C_mix); reason: the proof uses Lemma 4 only through (4.10); Lemma 4's constant is one such C_mix, so the source statement is a special case
--   - reading: R = T/(m + d), first assumed to be an integer ≥ 1 (p. 10) → R : ℕ with 1 ≤ R and T = (m + d)R gates; reason: Section 4's standing assumption for Lemmas 5–7
--   - encoding: a fixed weight-two Pauli P_e on each pair e (e.g. Z⊗Z) → an arbitrary choice pe : PairPauliChoice n, universally quantified; reason: the paper fixes any such choice; the statement holds for each
--   - encoding: operators on the real Hilbert space g_n, Loewner order ⪯, |X⟩⟨X|, I_{g_n}, Tr → real D×D matrices GOp n in the orthonormal Pauli basis p°_n of g_n; A ⪯ B as (B − A).PosSemidef; |X⟩⟨X| = vecMulVec (coord X) (coord X); I = 1; Tr = Matrix.trace; reason: eq. (2.1): p°_n is an orthonormal basis of g_n, so the coordinate map is an isometry; same instances
--   - encoding: E[· | past blocks] of an operator-valued variable, Loewner inequality → entrywise conditional expectation given the σ-algebra of the first r(m+d) gates; the Loewner inequality holds almost surely; reason: conditional expectations are defined almost surely; same content
--   - encoding: segments numbered from 1 → r : ℕ with r < R (0-based); reason: Lean convention
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Lemma 5, p. 14

import Mathlib
import Definitions.hex_5a.hex_c6.Def_OneGateComplexity_Selector

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Lemma 5 (arXiv:2609.17457v1, p. 14). Block model with `C_mix` satisfying (4.10) (Lemma 4),
`R ≥ 1` blocks and a choice of `P_e`. For `λ = αn` with `α > 0` sufficiently small, for every
active segment `r` (0-based, `r < R`), `H^raw_r = Σ_{j ∈ segment r} C_j` satisfies
`E[e^{λ H^raw_r} − I | past blocks] ⪯ (16λd/D) I` (4.13) almost surely, where the past blocks are the
gates of blocks `0, …, r − 1` (not the mixing segment immediately preceding segment `r`). -/
theorem lemma_5 :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ Cmix : ℕ, MixingBound Cmix → ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∀ (n R : ℕ) (pe : PairPauliChoice n), 1 ≤ R → ∀ r : ℕ, r < R →
        ∀ᵐ ω ∂(circuitLaw n (blockT Cmix n R)),
          loewnerLE
            (condExpOp (circuitLaw n (blockT Cmix n R)) (pastSigma (r * blockLen Cmix n))
              (fun ω' => NormedSpace.exp ((α * n) • Hraw Cmix R pe r ω') - 1) ω)
            ((16 * (α * n) * (actLen n : ℝ) / (Ddim n : ℝ)) • (1 : GOp n)) := by sorry

end OneGateComplexity

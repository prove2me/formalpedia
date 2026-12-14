-- Prove2me | Theorems.hex_06.hex_b9.Thm_BeyondKappaQLS_theorem_2
-- name    : BeyondKappaQLS.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:50.301544+00:00
-- url     : https://prove2.me/theorems/06b9cc42-bfe2-5619-8d36-698921bcbb9f
-- title:
--   Theorem 2 (beyond-$\kappa$ solver from the strong truncation property)
-- statement:
--   Let $U$ be a quantum linear system solver with the strong truncation property (Definition 2). Then there is a constant $C>0$, depending only on $U$, such that the following holds for every instance: $A$ invertible with $\|A\|\le1$ block encoded by $O_A$, $|b\rangle$ a normalized state prepared by $O_b$, $x=A^{-1}|b\rangle$, $|x\rangle=x/\|x\|$. For every $0<\varepsilon<1$ and every $\alpha_{\kappa_{\mathrm{eff}}}\ge\kappa_{\mathrm{eff}}(\varepsilon)$ (Theorem 1), $U(O_A,O_b,\alpha_{\kappa_{\mathrm{eff}}},\varepsilon)$ succeeds with probability $\|(\langle0|\otimes I)U|00\rangle\|^2>1/2$, and
--   $$\Big\|\frac{(\langle0|\otimes I)U|00\rangle}{\|(\langle0|\otimes I)U|00\rangle\|}-|x\rangle\Big\|\le C\varepsilon\qquad(69).$$
--
--   Differences from the source:
--   - reading: O(ε) (Eq. (30): within a fixed constant factor of ε) → ≤ C·ε with an explicit constant C > 0 quantified before the instance and ε; reason: the Section 2.3 convention (p. 14)
--   - encoding: with success probability > 1/2, ‖normalized (⟨0|⊗I)U|00⟩ − target‖ = O(ε) → Succeeds: ‖(⟨0|⊗I)U|00⟩‖² > 1/2 and ‖normalize((⟨0|⊗I)U|00⟩) − target‖ ≤ Cε; reason: Eq. (30) (p. 14) states both conditions together
--   - reading: A block encoded by O_A (Eq. (20), A = G_1† O_A G_0) → standard form A = (⟨0|⊗I) O_A (|0⟩⊗I), O_A unitary on ℂ^{nA} ⊗ ℂ^N for every ancilla size nA ≥ 1; reason: the paper's first simplified form (p. 12), used by its solvers (Eq. (100)); any block encoding with query-free isometries G_0, G_1 becomes one of this form at the same query cost
--   - encoding: an invertible square matrix A, vectors |b⟩, x → A : Matrix (Fin N) (Fin N) ℂ, vectors Fin N → ℂ, every N; reason: the paper's finite-dimensional setting; same objects
--   - generalization: U a quantum linear system solver: a unitary on ancilla ⊗ system → U any map from (N, n_A, O_A, O_b, κ, ε) to a matrix on (ancilla ⊗ system), ancilla type allowed to depend on the oracles, unitarity not required; reason: the conclusion follows from (68) and Corollary 4 alone; unitary solvers are a special case
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Theorem 2, p. 23

import Mathlib
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

/-- **Theorem 2** (beyond-κ solver based on effective matrix truncation, arXiv:2607.07691v2,
p. 23). Let `U` be a quantum linear system solver with the strong truncation property
(Definition 2). Then there is a constant `C > 0` such that for every instance (`A` invertible with
`‖A‖ ≤ 1` block encoded by `O_A`, `|b⟩` a normalized state prepared by `O_b`, `x = A⁻¹|b⟩`), every
`0 < ε < 1` and every `α_κeff ≥ κ_eff(ε)` (Theorem 1), `U(O_A, O_b, α_κeff, ε)` succeeds with
probability `> 1/2` and its normalized output is within `Cε` of `|x⟩` (69). -/
theorem theorem_2 (U : Solver (ℝ × ℝ)) (hU : HasStrongTruncation U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
      (b : Fin N → ℂ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
      (Ob : Matrix (Fin N) (Fin N) ℂ), IsQLSInstance A b OA Ob →
      ∀ α ε : ℝ, 0 < ε → ε < 1 → effCond A b ε ≤ α →
        Succeeds (U N nA OA Ob (α, ε)).output (normalize (solution A b)) (C * ε) := by sorry

end BeyondKappaQLS

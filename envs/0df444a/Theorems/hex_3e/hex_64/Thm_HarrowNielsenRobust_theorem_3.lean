-- Prove2me | Theorems.hex_3e.hex_64.Thm_HarrowNielsenRobust_theorem_3
-- name    : HarrowNielsenRobust.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:13.142478+00:00
-- url     : https://prove2.me/theorems/3e64369b-b34d-564e-be4a-c3ffb6aa4b9b
-- title:
--   Theorem 3 — $\rho(\mathcal E)$ for separable gates: separable with $\operatorname{tr}_{AB}$ completely mixed
-- statement:
--   The set of density matrices $\sigma$ of $R_AABR_B$ such that $\sigma=\rho(\mathcal E)$ for some trace-preserving and separable quantum operation $\mathcal E$ is precisely the set of those $\sigma$ such that (a) $\sigma$ is separable with respect to the $R_AA:BR_B$ cut, and (b) $\operatorname{tr}_{AB}(\sigma)$ is the completely mixed state $I/(d_Ad_B)$ of $R_AR_B$.
--
--   Differences from the source:
--   - encoding: σ separable: σ = Σ_j p_j ρ_j^{R_AA} ⊗ ρ_j^{BR_B} (Eq. (15)) → IsSepOp σ: σ = Σ_j P_j ⊗ Q_j with P_j, Q_j PSD; reason: for a density matrix the two are equivalent (normalize each term)
--   - encoding: ρ(E) on R_A A B R_B, cut R_A A : B R_B (Eq. (5)) → choi E indexed by ((r,x),(y,s)) ∈ (a×a)×(b×b); the cut is the outer product; reason: same operator, reordered tensor factors
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
-- source:
--   arXiv:quant-ph/0301108v1, Theorem 3, p. 4

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Theorem 3, arXiv:quant-ph/0301108v1, p. 4. A density matrix `σ` of `R_A A B R_B` equals `ρ(E)`
for some trace-preserving separable quantum operation `E` if and only if (a) `σ` is separable with
respect to the `R_A A : B R_B` cut and (b) `tr_{AB} σ` is the completely mixed state of `R_A R_B`. -/
theorem theorem_3 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (σ : Matrix ((a × a) × (b × b)) ((a × a) × (b × b)) ℂ) (hσ : IsDensity σ) :
    (∃ E : MatrixMap (a × b) (a × b) ℂ, IsChannel E ∧ IsSeparableOp E ∧ choi E = σ) ↔
      (IsSepOp σ ∧
        ptraceAB σ = (1 / ((Fintype.card a : ℂ) * Fintype.card b)) • (1 : Matrix (a × b) (a × b) ℂ)) := by sorry

end HarrowNielsenRobust

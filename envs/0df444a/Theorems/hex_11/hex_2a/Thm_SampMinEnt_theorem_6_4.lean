-- Prove2me | Theorems.hex_11.hex_2a.Thm_SampMinEnt_theorem_6_4
-- name    : SampMinEnt.theorem_6_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:41.763396+00:00
-- url     : https://prove2.me/theorems/112adf16-c6d9-5155-b4f0-3ed7e2c2518d
-- title:
--   Theorem 6.4, p. 28 — splitting: $H(\emptyset|E)_{\rho^{\alpha^n}/\sigma}+\sum_jH(X_j|X_{>j}E)_{\rho^{\alpha^j}}\ge H(X_{>0}|E)_{\rho/\sigma}-\frac{n\log|X|}m$
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. For every path $\alpha^n\in[m]^n$,
--   $$H(\emptyset|E)_{\rho^{\alpha^n}/\sigma}+\sum_{j=1}^nH(X_j|X_{>j}E)_{\rho^{\alpha^j}}\ge H(X_{>0}|E)_{\rho/\sigma}-\frac{n\log|X|}m\quad(45).$$
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - encoding: X_{>0} → X^n (Finset.univ); reason: X_{>0} = X^n by definition
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Theorem 6.4, p. 28 (PDF 28)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers
import Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting
import Definitions.hex_03.hex_06.Def_SampMinEnt_SplitStates

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Theorem 6.4 ("Splitting"), p. 28: "The split states satisfy
H(∅|E)_{ρ^{α^n}/σ} + Σ_{j=1}^n H(X_j|X_{>j}E)_{ρ^{α^j}} ≥ H(X_{>0}|E)_{ρ/σ} − n log|X|/m. (45) for
any α^n ∈ [m]^n."
`pathWeight Ψ σ m univ α` is the left side of (45); `X_{>0} = X^n`.
-/

namespace SampMinEnt

/-- Theorem 6.4: every path of split states has weight at least `H(X^n|E)_{ρ/σ} − n log|X|/m`. -/
theorem theorem_6_4 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) (α : Fin n → Fin m) :
    entXE Finset.univ (stateXE Ψ) σ - ((n * Real.logb 2 (Fintype.card X) / m : ℝ) : EReal) ≤
      pathWeight Ψ σ m Finset.univ α := by sorry

end SampMinEnt

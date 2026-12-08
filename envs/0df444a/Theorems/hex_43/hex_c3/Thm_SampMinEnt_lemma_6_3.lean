-- Prove2me | Theorems.hex_43.hex_c3.Thm_SampMinEnt_lemma_6_3
-- name    : SampMinEnt.lemma_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:06.362156+00:00
-- url     : https://prove2.me/theorems/43c31595-0f3b-5caa-95a2-492afefc12ea
-- title:
--   Lemma 6.3, p. 28 — split states: orthogonality, resolution of $|\Psi\rangle$, leaf distribution, single projection, classicality, $H(\emptyset|E)$ monotone
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. (i) For each level $j\in[n]$ the $|\Psi^{\alpha^j}\rangle$ are pairwise orthogonal. (ii) $\sum_{\alpha^n}|\Psi^{\alpha^n}\rangle=|\Psi\rangle$, and $\omega(\alpha^n)=\operatorname{tr}|\Psi^{\alpha^n}\rangle\langle\Psi^{\alpha^n}|$ is a probability distribution on $[m]^n$. (iii) $|\Psi^{\alpha^j}\rangle=Q^{\alpha^j}_{X_{\le j}R}|\Psi\rangle$. (iv) Every $\rho^{\alpha^j}_{X^nE}$ ($0\le j\le n$) is classical on $X^n$. (v) For every $\sigma'_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma'_E$: $H(\emptyset|E)_{\rho^{\alpha^j}/\sigma'}\ge H(\emptyset|E)_{\rho/\sigma'}$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - reading: (v) for all σ = σ_E → for every σ′_E ≥ 0 with supp ρ_E ⊆ supp σ′_E, the split states being built with the setting's σ; reason: the printed 'for all σ'; the support condition is footnote 14
--   - encoding: (iv) for every j ∈ [n] → for every 0 ≤ j ≤ n; reason: j = 0 is the hypothesis itself
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.3, p. 28 (PDF 28)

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
König, Renner, arXiv:0712.4291v1, Lemma 6.3 (Properties of the split states), p. 28: "(i) The
states {|Ψ^{α^j}⟩}_{α^j∈[m]^j} are pairwise orthogonal for a fixed j ∈ [n]. (ii) The states
{|Ψ^{α^n}⟩}_{α^n∈[m]^n} form an orthogonal resolution of |Ψ⟩, i.e., Σ_{α^n∈[m]^n} |Ψ^{α^n}⟩ = |Ψ⟩. In
particular, ω(α^n) := tr|Ψ^{α^n}⟩⟨Ψ^{α^n}| defines a probability distribution on [m]^n. (iii) The
state |Ψ^{α^j}⟩ can be obtained by a single projection on X_{≤j}R, i.e., |Ψ^{α^j}⟩ =
Q^{α^j}_{X_{≤j}R}|Ψ⟩. (iv) For every j ∈ [n] and α^j ∈ [m]^j, the state ρ^{α^j}_{X^nE} is classical
on X^n. (v) For all σ = σ_E, we have H(∅|E)_{ρ^{α^j}/σ} ≥ H(∅|E)_{ρ/σ}."
In (v) the split states are built with the setting's `σ` and the inequality holds for every
nonnegative `σ'_E` with `supp ρ_E ⊆ supp σ'_E` (footnote 14).
-/

namespace SampMinEnt

/-- Lemma 6.3 (i)-(v). -/
theorem lemma_6_3 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) :
    -- (i)
    (∀ (j : ℕ), 1 ≤ j → j ≤ n → ∀ α β : Fin j → Fin m, α ≠ β →
      inner (splitState Ψ σ m j α) (splitState Ψ σ m j β) = 0) ∧
    -- (ii)
    (∑ α : Fin n → Fin m, splitState Ψ σ m n α = Ψ) ∧ IsProbDist (leafDist Ψ σ m) ∧
    -- (iii)
    (∀ (j : ℕ) (hj : j < n) (α : Fin (j + 1) → Fin m),
      splitState Ψ σ m (j + 1) α = splitProj Ψ σ m j hj α *ᵥ Ψ) ∧
    -- (iv)
    (∀ (j : ℕ), j ≤ n → ∀ α : Fin j → Fin m, IsClassicalOn (stateXE (splitState Ψ σ m j α))) ∧
    -- (v)
    (∀ σ' : Matrix E E ℂ, σ'.PosSemidef → SuppLE (margE (stateXE Ψ)) σ' →
      ∀ (j : ℕ), j ≤ n → ∀ α : Fin j → Fin m,
        entEmptyE (stateXE Ψ) σ' ≤ entEmptyE (stateXE (splitState Ψ σ m j α)) σ') := by sorry

end SampMinEnt

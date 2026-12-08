-- Prove2me | Theorems.hex_15.hex_8e.Thm_SampMinEnt_lemma_6_6
-- name    : SampMinEnt.lemma_6_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:20.232486+00:00
-- url     : https://prove2.me/theorems/158e2ce8-f205-5991-a2d5-899d741c9426
-- title:
--   Lemma 6.6, p. 31 — recombined states: orthogonality, resolution, recursion $|\hat\Psi^{\alpha^j}\rangle=Q^{\alpha^j}|\hat\Psi^{\alpha^{j-1}}\rangle$, single projector, entropy bounds
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. For any $\Gamma\subseteq[m]^n$ and the recombined states $|\hat\Psi^{\alpha^j}\rangle$: (i) for each level $j\in[n]$ they are orthogonal; (ii) $\sum_{\alpha_j\in[m]}|\hat\Psi^{(\alpha^{j-1},\alpha_j)}\rangle=|\hat\Psi^{\alpha^{j-1}}\rangle$; (iii) $|\hat\Psi^{\alpha^j}\rangle=Q^{\alpha^j}_{X_{\le j}R}|\hat\Psi^{\alpha^{j-1}}\rangle$; (iv) for $0\le j\le n$ there is a projector $T$ on $X^nR$ with $|\hat\Psi^{\alpha^j}\rangle=(T\otimes\mathrm{id}_E)|\Psi\rangle$, and $H(\emptyset|E)_{\hat\rho^{\alpha^j}/\sigma'}\ge H(\emptyset|E)_{\rho/\sigma'}$ for every $\sigma'_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma'_E$; (v) $H(X_j|X_{>j}E)_{\hat\rho^{\alpha^j}}\ge H(X_j|X_{>j}E)_{\rho^{\alpha^j}}$; (vi) $H(\emptyset|E)_{\hat\rho^{\alpha^n}/\sigma}\ge H(\emptyset|E)_{\rho^{\alpha^n}/\sigma}$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - reading: (ii) Σ_{α^j∈[m]} with the index set printed {…}_{α^j∈[m]^j} → the sum over the last label α_j ∈ [m] with α^{j−1} fixed; reason: the displayed identity sums over α_j only
--   - reading: (iv) for σ = σ_E arbitrary → every σ′_E ≥ 0 with supp ρ_E ⊆ supp σ′_E; reason: footnote 14
--   - encoding: T^{α^j}_{X_{≤n}R} → a projector T on X^n ⊗ R acting as T ⊗ id_E; reason: the omitted-identity convention
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.6, p. 31 (PDF 31)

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
König, Renner, arXiv:0712.4291v1, Lemma 6.6, p. 31: "The recombined states have the following
properties. (i) The states {|Ψ̂^{α^j}⟩}_{α^j∈[m]^j} are orthogonal for a fixed j ∈ [n]. (ii) The states
{|Ψ̂^{α^j}⟩}_{α^j∈[m]^j} form a resolution of |Ψ̂^{α^{j−1}}⟩, i.e., Σ_{α_j∈[m]} |Ψ̂^{α^j}⟩ = |Ψ̂^{α^{j−1}}⟩.
(iii) The states satisfy the recursion relation |Ψ̂^{α^j}⟩ = Q^{α^j}_{X_{≤j}R}|Ψ̂^{α^{j−1}}⟩ for all
j ∈ [n] and α^j ∈ [m]^j. (iv) For every j = 0, …, n, there is a projector T^{α^j}_{X_{≤n}R} such that
|Ψ̂^{α^j}⟩ = T^{α^j}_{X_{≤n}R}|Ψ⟩. In particular, for σ = σ_E arbitrary, we have
H(∅|E)_{ρ̂^{α^j}/σ} ≥ H(∅|E)_{ρ/σ}. (v) We have H(X_j|X_{>j}E)_{ρ̂^{α^j}} ≥ H(X_j|X_{>j}E)_{ρ^{α^j}} for
all j ∈ [n] and α^j ∈ [m]^j. (vi) For all α^n ∈ [m]^n, we have H(∅|E)_{ρ̂^{α^n}/σ} ≥
H(∅|E)_{ρ^{α^n}/σ}."
Definition 6.5: "Let Γ ⊆ [m]^n be arbitrary." In (ii) the sum is over the last label `α_j` with
`α^{j−1}` fixed (`Fin.snoc`). `T_{X_{≤n}R}` acts on `X^n R` and as the identity on `E`.
-/

namespace SampMinEnt

/-- Lemma 6.6 (i)-(vi), for an arbitrary `Γ ⊆ [m]^n`. -/
theorem lemma_6_6 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) (Γ : Finset (Fin n → Fin m)) :
    -- (i)
    (∀ (j : ℕ) (hj : j ≤ n), 1 ≤ j → ∀ α β : Fin j → Fin m, α ≠ β →
      inner (recState Ψ σ m Γ j hj α) (recState Ψ σ m Γ j hj β) = 0) ∧
    -- (ii)
    (∀ (j : ℕ) (hj : j < n) (α : Fin j → Fin m),
      ∑ a : Fin m, recState Ψ σ m Γ (j + 1) hj (Fin.snoc α a) = recState Ψ σ m Γ j hj.le α) ∧
    -- (iii)
    (∀ (j : ℕ) (hj : j < n) (α : Fin (j + 1) → Fin m),
      recState Ψ σ m Γ (j + 1) hj α = splitProj Ψ σ m j hj α *ᵥ recState Ψ σ m Γ j hj.le (Fin.init α)) ∧
    -- (iv)
    (∀ (j : ℕ) (hj : j ≤ n) (α : Fin j → Fin m),
      (∃ T : Matrix ((Fin n → X) × R) ((Fin n → X) × R) ℂ, IsProj T ∧
        recState Ψ σ m Γ j hj α =
          (Matrix.of fun v w : ((Fin n → X) × E) × R =>
            if v.1.2 = w.1.2 then T (v.1.1, v.2) (w.1.1, w.2) else 0) *ᵥ Ψ) ∧
      ∀ σ' : Matrix E E ℂ, σ'.PosSemidef → SuppLE (margE (stateXE Ψ)) σ' →
        entEmptyE (stateXE Ψ) σ' ≤ entEmptyE (stateXE (recState Ψ σ m Γ j hj α)) σ') ∧
    -- (v)
    (∀ (j : Fin n) (α : Fin (j.val + 1) → Fin m),
      entCoord j (above n (j.val + 1)) (stateXE (splitState Ψ σ m (j.val + 1) α)) ≤
        entCoord j (above n (j.val + 1)) (stateXE (recState Ψ σ m Γ (j.val + 1) j.isLt α))) ∧
    -- (vi)
    (∀ α : Fin n → Fin m,
      entEmptyE (stateXE (splitState Ψ σ m n α)) σ ≤
        entEmptyE (stateXE (recState Ψ σ m Γ n le_rfl α)) σ) := by sorry

end SampMinEnt

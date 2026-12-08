-- Prove2me | Theorems.hex_1b.hex_59.Thm_BHPRindler_lemma_15
-- name    : BHPRindler.lemma_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:19.30459+00:00
-- url     : https://prove2.me/theorems/1b59fda8-ec56-5370-ac94-e5314e59b9ce
-- title:
--   Lemma 15 — the off-diagonal part of $\sigma_A^{(k)}$ is a combination of the step operators $E_{ij}^{(k)}$ with $k$-independent coefficients
-- statement:
--   Let $d\ge2$ and $\beta\in\mathbb C^d$ a unit vector. There are coefficients $e_{ij}$ ($i\ne j$), independent of $k$, such that for every $k\ge1$ the off-diagonal part of $\sigma_A^{(k)}$ equals $\frac1d\sum_{i\ne j}e_{ij}E_{ij}^{(k)}$, $E_{ij}^{(k)}$ the $k$-th completely symmetric representation of the step operator $E_{ij}=e_{ij}$. (One choice is $e_{ij}=d\,\beta_i\bar\beta_j$.)
--
--   Differences from the source:
--   - encoding: blocks indexed by k ≥ 1 (σ_A^{(k)}, σ_C^{(k)}) → Lean index k′ = k − 1 ≥ 0: sigmaA d β k′ = σ_A^{(k′+1)} on Sym^{k′+1}, sigmaC d β k′ = σ_C^{(k′+1)} on Sym^{k′}; reason: avoids natural-number subtraction k − 1; same family of statements
--   - encoding: input qudit Σ βᵢ a_i†|vac⟩ (normalized, standing assumption of Sec. 3.2) → unit vector β : Fin d → ℂ (DepolGaussian.IsUnitVec); reason: same inputs
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Lemma 15, p. 25

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Lemma 15** (arXiv:1007.0997v3, p. 25). For `d ≥ 2` and a normalized input there are
coefficients `e_{ij}` (`i ≠ j`), independent of `k`, such that for every `k ≥ 1` the off-diagonal
part of `σ_A^{(k)}` is `(1/d) ∑_{i≠j} e_{ij} E_{ij}^{(k)}`, a combination of the step operators in the
`k`-th completely symmetric representation (Lean index `k = k' + 1`). -/
theorem lemma_15 (d : ℕ) (hd : 2 ≤ d) (β : Fin d → ℂ) (hβ : DepolGaussian.IsUnitVec β) :
    ∃ e : {p : Fin d × Fin d // p.1 ≠ p.2} → ℂ, ∀ k : ℕ,
      sigmaA d β k - diagPart (sigmaA d β k) =
        (1 / (d : ℂ)) • ∑ p, e p • dGamma d (k + 1) (genE p) := by sorry

end BHPRindler

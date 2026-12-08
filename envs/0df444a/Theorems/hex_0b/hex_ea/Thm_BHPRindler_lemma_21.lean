-- Prove2me | Theorems.hex_0b.hex_ea.Thm_BHPRindler_lemma_21
-- name    : BHPRindler.lemma_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:38.322061+00:00
-- url     : https://prove2.me/theorems/0bea38f9-ec5a-59ac-97bf-165b246bf033
-- title:
--   Lemma 21 — $\sigma_C^{(k+1)}=\bar\sigma_A^{(k)}+I$ for all $k\ge1$
-- statement:
--   Let $d\ge2$ and $\beta\in\mathbb C^d$ a unit vector. For every $k\ge1$, $\sigma_C^{(k+1)}=\overline{\sigma_A^{(k)}}+I$ on the $k$-photon space $\mathrm{Sym}^k(\mathbb C^d)$ (identity of size $\binom{d+k-1}{k}$; bar = entrywise conjugation in the occupation basis).
--
--   Differences from the source:
--   - encoding: blocks indexed by k ≥ 1 (σ_A^{(k)}, σ_C^{(k)}) → Lean index k′ = k − 1 ≥ 0: sigmaA d β k′ = σ_A^{(k′+1)} on Sym^{k′+1}, sigmaC d β k′ = σ_C^{(k′+1)} on Sym^{k′}; reason: avoids natural-number subtraction k − 1; same family of statements
--   - encoding: input qudit Σ βᵢ a_i†|vac⟩ (normalized, standing assumption of Sec. 3.2) → unit vector β : Fin d → ℂ (DepolGaussian.IsUnitVec); reason: same inputs
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Lemma 21, p. 29

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Lemma 21** (arXiv:1007.0997v3, p. 29). For `d ≥ 2`, a normalized input and every `k ≥ 1`,
`σ_C^{(k+1)} = \overline{σ_A^{(k)}} + I` on the `k`-photon space `Sym^k(ℂ^d)` (Lean: `k = k' + 1`,
`sigmaC d β (k'+1) = σ_C^{(k'+2)}`, `sigmaA d β k' = σ_A^{(k'+1)}`). -/
theorem lemma_21 (d : ℕ) (hd : 2 ≤ d) (β : Fin d → ℂ) (hβ : DepolGaussian.IsUnitVec β) :
    ∀ k : ℕ, sigmaC d β (k + 1) = (sigmaA d β k).map star + 1 := by sorry

end BHPRindler

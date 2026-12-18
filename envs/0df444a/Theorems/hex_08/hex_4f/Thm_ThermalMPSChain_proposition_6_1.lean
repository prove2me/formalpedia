-- Prove2me | Theorems.hex_08.hex_4f.Thm_ThermalMPSChain_proposition_6_1
-- name    : ThermalMPSChain.proposition_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:15.983328+00:00
-- url     : https://prove2.me/theorems/084fa5a6-c022-5166-9ce7-c6b1ec36e337
-- title:
--   Proposition 6.1 — Hermitian I + ΣF_ℓ, |supp F_ℓ| ≤ ℓ, ‖F_ℓ‖ ≤ γ^ℓ, γ ≤ 1/8: stabilizer combination, hence separable
-- statement:
--   On $n\ge1$ qubits, let $\gamma\le1/8$ and let $X$ be Hermitian with $X=I+\sum_{\ell=1}^nF_\ell$, where $|\operatorname{supp}(F_\ell)|\le\ell$ and $\|F_\ell\|\le\gamma^\ell$ (the $F_\ell$ need not be Hermitian). Then (i) $X$ is a nonnegative combination of stabilizer product states $|s_1\rangle\langle s_1|\otimes\cdots\otimes|s_n\rangle\langle s_n|$, and (ii) $X$ is separable (Definition 5.3).
--
--   Differences from the source:
--   - encoding: |supp(·)| ≤ ℓ → the operator is supported on some set of at most ℓ sites; reason: the least support is contained in every supporting set, so the two conditions are equivalent
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Proposition 6.1, p. 14 (PDF p. 16)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Proposition 6.1 (Quasilocal perturbations of the identity are separable).**
arXiv:2602.13386v2, Proposition 6.1, p. 14.

On `n ≥ 1` qubits, let `γ ≤ 1/8` and let `X` be Hermitian with `X = I + ∑_{ℓ=1}^n F_ℓ`, where
`|supp(F_ℓ)| ≤ ℓ` (any set of at most `ℓ` sites) and `‖F_ℓ‖ ≤ γ^ℓ`. Then (i) `X` is a nonnegative
combination of stabilizer product states `|s₁⟩⟨s₁| ⊗ ⋯ ⊗ |sₙ⟩⟨sₙ|`, and (ii) `X` is separable
(Definition 5.3). The `F_ℓ` are not assumed Hermitian. -/
theorem proposition_6_1 (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (hγ : γ ≤ 1 / 8) (X : Op n)
    (hX : X.IsHermitian) (F : ℕ → Op n) (hdecomp : X = 1 + ∑ ℓ ∈ Finset.Icc 1 n, F ℓ)
    (hF : ∀ ℓ ∈ Finset.Icc 1 n,
      (∃ S : Finset (Fin n), S.card ≤ ℓ ∧ IsSupportedOn (F ℓ) ↑S) ∧ opNorm (F ℓ) ≤ γ ^ ℓ) :
    InStabCone X ∧ IsSeparable X := by sorry

end ThermalMPSChain

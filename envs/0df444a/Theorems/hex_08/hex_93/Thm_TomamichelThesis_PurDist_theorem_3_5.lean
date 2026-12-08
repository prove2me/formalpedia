-- Prove2me | Theorems.hex_08.hex_93.Thm_TomamichelThesis_PurDist_theorem_3_5
-- name    : TomamichelThesis.PurDist.theorem_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:25.796385+00:00
-- url     : https://prove2.me/theorems/08933832-86b2-5f7d-aa93-2f675e350dfd
-- title:
--   Theorem 3.5 (Uhlmann's theorem for purified distance) — every purification of $\rho$ has a purification of $\tau$ at distance $P(\rho,\tau)$
-- statement:
--   Let $\rho,\tau\in\mathcal S_\le(\mathcal H)$, let $\mathcal H'\cong\mathcal H$ (equal dimension) and let $|\varphi\rangle\in\mathcal H\otimes\mathcal H'$ be a purification of $\rho$, i.e. $\operatorname{tr}_{\mathcal H'}|\varphi\rangle\langle\varphi|=\rho$. Then there is a purification $|\vartheta\rangle\in\mathcal H\otimes\mathcal H'$ of $\tau$ with
--   $$P(\rho,\tau)=P(\varphi,\vartheta),$$
--   where $P(\varphi,\vartheta)$ is the purified distance between the operators $|\varphi\rangle\langle\varphi|$ and $|\vartheta\rangle\langle\vartheta|$ on $\mathcal H\otimes\mathcal H'$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ (Section 3.2, p. 47; Section 2.2, p. 34); S≤(H) = {ρ ∈ P(H) : 0 < tr ρ ≤ 1} (p. 35) → H = ℂ^n, H′ = ℂ^m for finite index types n, m; H ⊗ H′ = ℂ^(n × m); operators are complex matrices; ρ ∈ S≤(H) is IsSubNormalized ρ (PosSemidef, 0 < Re tr ρ ≤ 1); √· and ‖·‖₁ by the continuous functional calculus; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n and the trace of a positive operator is real; same instances
--   - encoding: H′ ≅ H; |φ⟩, |ϑ⟩ ∈ H ⊗ H′ purifications; P(φ, ϑ) → Fintype.card m = Fintype.card n; vectors φ, ϑ : n × m → ℂ with partialTrace (pureOp φ) = ρ; purifiedDist (pureOp φ) (pureOp ϑ); reason: finite-dimensional Hilbert spaces are isomorphic iff they have equal dimension; the thesis identifies a vector with its rank-one operator (p. 38); same instances
-- source:
--   arXiv:1203.2142v2, Theorem 3.5, p. 52

import Mathlib
import Definitions.hex_51.hex_f9.Def_TomamichelThesis_PurDist_IsSubNormalized
import Definitions.hex_ef.hex_2b.Def_TomamichelThesis_PurDist_IsPurification
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- **Theorem 3.5 (Uhlmann's Theorem for Purified Distance)**, Tomamichel, arXiv:1203.2142v2,
p. 52. Let `ρ, τ ∈ S≤(H)`, `H′ ≅ H` (here `H = ℂ^n`, `H′ = ℂ^m` with `dim H′ = dim H`) and
`|φ⟩ ∈ H ⊗ H′` a purification of `ρ`. Then there is a purification `|ϑ⟩ ∈ H ⊗ H′` of `τ` with
`P(ρ, τ) = P(φ, ϑ)`, where `φ, ϑ` stand for the operators `|φ⟩⟨φ|, |ϑ⟩⟨ϑ|`. -/
theorem theorem_3_5 {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (hm : Fintype.card m = Fintype.card n) (ρ τ : Matrix n n ℂ)
    (hρ : IsSubNormalized ρ) (hτ : IsSubNormalized τ) (φ : n × m → ℂ)
    (hφ : IsPurification φ ρ) :
    ∃ ϑ : n × m → ℂ, IsPurification ϑ τ ∧
      TomamichelThesis.Smooth.purifiedDist ρ τ = TomamichelThesis.Smooth.purifiedDist (pureOp φ) (pureOp ϑ) := by sorry

end TomamichelThesis.PurDist

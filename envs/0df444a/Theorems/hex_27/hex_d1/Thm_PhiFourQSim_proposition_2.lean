-- Prove2me | Theorems.hex_27.hex_d1.Thm_PhiFourQSim_proposition_2
-- name    : PhiFourQSim.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:25.491648+00:00
-- url     : https://prove2.me/theorems/27d19a65-f903-5697-968e-c5f9332c5cc2
-- title:
--   Proposition 2 — $|\langle\psi|M|\psi\rangle|\le\sqrt{\langle\psi|M^2|\psi\rangle}$ for a Hermitian operator $M$
-- statement:
--   Let $M$ be a Hermitian (possibly unbounded) operator on a complex inner-product space, i.e. a linear operator defined on a subspace $\mathrm{dom}\,M$ with $\langle Mx,y\rangle=\langle x,My\rangle$ for all $x,y\in\mathrm{dom}\,M$, and let $\psi$ be a unit vector with $\psi\in\mathrm{dom}\,M$ and $M\psi\in\mathrm{dom}\,M$. Then
--   $$|\langle\psi|M|\psi\rangle|\ \le\ \sqrt{\langle\psi|M^2|\psi\rangle},$$
--   where $\langle\psi|M|\psi\rangle=\langle\psi,M\psi\rangle$ and $\langle\psi|M^2|\psi\rangle=\operatorname{Re}\langle\psi,M(M\psi)\rangle$.
--
--   Differences from the source:
--   - generalization: M a Hermitian operator → M : K →ₗ.[ℂ] K a partially defined linear map, symmetric on its domain (M.IsFormalAdjoint M), on any complex inner-product space K; reason: every bounded Hermitian operator (domain ⊤) and every self-adjoint or merely symmetric unbounded operator is an instance
--   - reading: |ψ⟩ a quantum state → ψ a unit vector with ψ ∈ dom M and Mψ ∈ dom M; reason: states are normalized, and ⟨ψ|M|ψ⟩, ⟨ψ|M²|ψ⟩ are defined only for ψ in the domain of M²
--   - encoding: |⟨ψ|M|ψ⟩| and ⟨ψ|M²|ψ⟩ → ‖⟪ψ, Mψ⟫‖ (complex modulus) and Re ⟪ψ, M(Mψ)⟫; reason: ⟪ψ, M(Mψ)⟫ = ‖Mψ‖² is real for symmetric M, so the real part loses nothing and the square root never sees a negative number
-- source:
--   arXiv:1111.3633v2, Proposition 2, p. 24

import Mathlib

set_option autoImplicit false

namespace PhiFourQSim

/-- **Proposition 2** (arXiv:1111.3633v2, Proposition 2, p. 24). Let `M` be a Hermitian operator
and `|ψ⟩` a quantum state. Then `|⟨ψ|M|ψ⟩| ≤ √⟨ψ|M²|ψ⟩`.

**Formalization Note** `M` is a possibly unbounded operator, i.e. a partially defined `ℂ`-linear
map `M : K →ₗ.[ℂ] K` on a complex inner-product space `K`; "Hermitian" is read as symmetric on its
domain (`M.IsFormalAdjoint M`: `⟪M x, y⟫ = ⟪x, M y⟫` for `x, y` in the domain), which includes every
self-adjoint operator and every bounded Hermitian operator (domain `⊤`). The state `ψ` is a unit
vector in the domain of `M²` (`ψ ∈ dom M` and `Mψ ∈ dom M`), so that both expectation values are
defined; `⟨ψ|M²|ψ⟩ = Re ⟪ψ, M(Mψ)⟫ = ‖Mψ‖² ≥ 0`, so the square root is never clamped. -/
theorem proposition_2 {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M : K →ₗ.[ℂ] K) (hM : M.IsFormalAdjoint M)
    (ψ : M.domain) (hMψ : M ψ ∈ M.domain) (hψ : ‖(ψ : K)‖ = 1) :
    ‖inner ℂ (ψ : K) (M ψ)‖ ≤ Real.sqrt (RCLike.re (inner ℂ (ψ : K) (M ⟨M ψ, hMψ⟩))) := by sorry

end PhiFourQSim

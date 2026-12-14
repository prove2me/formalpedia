-- Prove2me | Theorems.hex_01.hex_fe.Thm_MatDiffQ_eq_C17
-- name    : MatDiffQ.eq_C17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:57.555481+00:00
-- url     : https://prove2.me/theorems/01fe5427-071d-5b02-b50e-efefc84ed745
-- title:
--   Eq. (C17) — X_β = (1 + e^{βA})⁻¹ is a fixed point of (C15) iff C = X_βΓ + ΓX_β
-- statement:
--   Let $A$ be Hermitian, $\Gamma\succeq0$, $\beta\in\mathbb R$, $B=-iA-\Gamma$ and $X_\beta=(1+e^{\beta A})^{-1}$. Then $0=B^\dagger X_\beta+X_\beta B+C$ if and only if $C=X_\beta\Gamma+\Gamma X_\beta$.
--
--   Differences from the source:
--   - generalization: 0 = B†X_β + X_βB + C ⟹ C = X_βΓ + ΓX_β → ⟺; reason: the converse is the same computation; the implication is one direction
--   - generalization: β ≥ 0 (inverse temperature) → every real β; reason: the identity holds for all β
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Eq. (C17) (fixed-point condition), p. 49

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix ComplexOrder

namespace MatDiffQ

/-- **Eq. (C17)** (fluctuation-dissipation condition; arXiv:2605.16195v1, p. 49). Let `A` be
Hermitian, `Γ ⪰ 0`, `B = −iA − Γ`, `β ∈ ℝ` and `X_β = (1 + e^{βA})⁻¹` (C16). Then `X_β` is a
fixed point of Eq. (C15), `0 = B†X_β + X_β B + C`, if and only if `C = X_β Γ + Γ X_β`. -/
theorem eq_C17 {ι : Type} [Fintype ι] [DecidableEq ι] (A Γ C : Matrix ι ι ℂ) (β : ℝ)
    (hA : A.IsHermitian) (hΓ : Γ.PosSemidef) :
    (-(Complex.I • A) - Γ)ᴴ * (1 + expT β A)⁻¹ + (1 + expT β A)⁻¹ * (-(Complex.I • A) - Γ) + C = 0 ↔
      C = (1 + expT β A)⁻¹ * Γ + Γ * (1 + expT β A)⁻¹ := by sorry

end MatDiffQ

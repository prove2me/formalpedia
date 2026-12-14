-- Prove2me | Theorems.hex_08.hex_3d.Thm_ProductStateApprox_lemma_18_1
-- name    : ProductStateApprox.lemma_18_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:12.708854+00:00
-- url     : https://prove2.me/theorems/083d11b8-0d1e-5f85-8726-4a39455c35dc
-- title:
--   Lemma 18, part 1 (Chain Rule) — $I(A:BR)=I(A:R)+I(A:B|R)$
-- statement:
--   For every state $\rho$ on $A\otimes B\otimes R$ (finite-dimensional),
--   $$I(A:BR)=I(A:R)+I(A:B|R),$$
--   with $I(A:B)=S(A)+S(B)-S(AB)$ and $I(A:B|C)=S(AC)+S(BC)-S(ABC)-S(C)$ of Section 1.2, in nats.
--
--   Differences from the source:
--   - reading: I(A:B|R) in (25) → the Section 1.2 conditional mutual information, defined for every state on A ⊗ B ⊗ R; reason: Section 3.2 lists the chain rule among properties of mutual information without restricting R; on quantum-classical states it agrees with (24)
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Lemma 18, part 1 (Chain Rule), p. 18

import Mathlib
import Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Lemma 18, part 1 (Chain Rule), Eq. (25), p. 18: for every state `ρ` on `A ⊗ B ⊗ R`,
`I(A : BR) = I(A : R) + I(A : B | R)`, with the mutual informations and the conditional mutual
information of Section 1.2 (nats). -/
theorem lemma_18_1 {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (ρ : Matrix (α × β × γ) (α × β × γ) ℂ) (hρ : IsState ρ) :
    qMI ρ = qMI (margAC ρ) + qCMI ρ := by sorry

end ProductStateApprox

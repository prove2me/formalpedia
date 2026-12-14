-- Prove2me | Theorems.hex_0d.hex_c9.Thm_MittenQLDPC_abelian_distance_cap
-- name    : MittenQLDPC.abelian_distance_cap
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:57.116396+00:00
-- url     : https://prove2.me/theorems/0dc9b9b6-bf36-5451-bda4-c17a93e5777d
-- title:
--   Abelian distance cap (Section III) — over abelian $G$, $(a_1,0,a_0,0,0)^T$ is a logical $\bar Z$, so $d\le\operatorname{wt}(a_0)+\operatorname{wt}(a_1)$
-- statement:
--   Let $G$ be a finite abelian group and $A=[a_0\ a_1]$, $B=[b_0\ b_1]$ of the canonical form (1) with check weight 9 and $L(a_1)$, $R(b_1)$ full rank (Definition 4 with "non-abelian" replaced by "abelian"). Then $(a_1,a_0)^T$ is a codeword of $A$, the vector $(a_1,0,a_0,0,0)^T$ (blocks $D_1,\dots,D_5$) is a nontrivial logical $\bar Z$ operator of $\mathrm{LP}(A,B)$ ($\in\ker H_X\setminus\operatorname{rowspace}H_Z$), and hence $d(\mathrm{LP}(A,B))\le\operatorname{wt}(a_0)+\operatorname{wt}(a_1)$, the check weight of the base matrix $A$.
--
--   Differences from the source:
--   - reading: "the minimum-weight codeword (a₁, a₀)ᵀ of A" → (a₁, a₀)ᵀ is a codeword of A (no minimality claim); reason: the adjective is descriptive; A may have lighter codewords, and only the explicit logical is used for the cap
--   - reading: "if G were abelian … capping the distance of LP(A,B) at the check weight of its classical base matrices" → G abelian, A, B as in Definition 4 otherwise (IsMittenForm); d(LP(A,B)) ≤ wt(a₀) + wt(a₁); reason: the sentence is about the mitten construction with an abelian group; the check weight of A is wt(a₀) + wt(a₁)
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
-- source:
--   arXiv:2607.28795v2, Abelian distance cap for 1x2 base matrices (Section III, PDF 6), p. 6

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Abelian distance cap** (arXiv:2607.28795v2, Section III, p. 6). Let `G` be a finite abelian
group and `A = [a₀ a₁]`, `B = [b₀ b₁]` of the canonical form (1) with check weight 9 and `L(a₁)`,
`R(b₁)` full rank (Definition 4 with "non-abelian" replaced by "abelian"). Then `(a₁, a₀)ᵀ` is a
codeword of `A`, the vector `(a₁, 0, a₀, 0, 0)ᵀ` (blocks `D₁ … D₅` of (2)) is a nontrivial logical
`Z̄` operator of `LP(A, B)` (in `ker H_X ∖ rowspace H_Z`), and hence the distance of `LP(A, B)` is at
most `wt(a₀) + wt(a₁)`, the check weight of the base matrix `A`. -/
theorem abelian_distance_cap {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a₀ a₁ b₀ b₁ : GA G) (h : IsMittenForm a₀ a₁ b₀ b₁) :
    row2 a₀ a₁ *ᵥ ![a₁, a₀] = 0 ∧
    IsZLogical (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))
      (mittenVec (toVec a₁) 0 (toVec a₀) 0 0) ∧
    lpD (row2 a₀ a₁) (row2 b₀ b₁) ≤ ((wt a₀ + wt a₁ : ℕ) : ℕ∞) := by sorry

end MittenQLDPC

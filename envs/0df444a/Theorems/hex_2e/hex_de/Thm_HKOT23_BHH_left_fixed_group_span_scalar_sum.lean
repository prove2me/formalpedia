-- Prove2me | Theorems.hex_2e.hex_de.Thm_HKOT23_BHH_left_fixed_group_span_scalar_sum
-- name    : HKOT23.BHH.left_fixed_group_span_scalar_sum
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:35.481067+00:00
-- url     : https://prove2.me/theorems/2edea4cd-c2a2-53a6-ab45-a41bb953baf0
-- title:
--   Left-invariant elements in a finite group span are scalar averages
-- statement:
--   Let $G$ be a finite group, let $A$ be a complex algebra, and let $\sigma:G\to A$ be a monoid homomorphism. Suppose $M$ lies in the complex linear span of $\sigma(G)$ and satisfies $\sigma(g)M=M$ for every $g\in G$. Then there is $c\in\mathbb C$ with
--   $$M=c\sum_{g\in G}\sigma(g).$$
--
--   This determines invariant elements of the permutation-operator span up to their scalar normalization.
-- source:
--   Local Lean source: `Solutions/HKOT23FiniteGroupDoubleCommutant.lean`, lines 92–128 (module `Solutions.HKOT23FiniteGroupDoubleCommutant`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Module

theorem HKOT23.BHH.left_fixed_group_span_scalar_sum {G A : Type*} [Group G] [Fintype G]
    [Ring A] [Algebra ℂ A] (σ : G →* A) (M : A)
    (hM : M ∈ Submodule.span ℂ (Set.range σ))
    (hfix : ∀ g,σ g*M=M) : ∃ c : ℂ,M=c • ∑ g,σ g := by sorry

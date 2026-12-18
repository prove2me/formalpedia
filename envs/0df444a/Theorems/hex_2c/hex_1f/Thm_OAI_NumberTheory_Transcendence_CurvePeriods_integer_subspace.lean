-- Prove2me | Theorems.hex_2c.hex_1f.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_integer_subspace
-- name    : OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:16.271269+00:00
-- url     : https://prove2.me/theorems/2c1f5ca1-5005-53a2-9c24-554589659d20
-- title:
--   The subspace theorem for integer vectors with curve-period coefficients at infinity and algebraic coefficients at selected primes
-- statement:
--   "Lean also proves the subspace theorem with coefficients in $F$ at the infinite places and algebraic coefficients at the selected finite places." (Scope, lean/docs/382.md.)
--
--   Let $S$ be a finite set of rational primes and $d$ a finite index type with at least two elements. Let $A$ be a $d \times d$ complex matrix with linearly independent rows and all entries in `curvePeriodField`, and for each $p \in S$ let $B_p$ be a $d \times d$ matrix over $\overline{\mathbb Q_p}$ (`PadicAlgCl p`) with linearly independent rows and all entries algebraic over $\mathbb Q$. Let $\varepsilon > 0$. Then there is a finite set $U$ of proper $\mathbb Q$-subspaces of $\mathbb Q^d$ such that every nonzero integer vector $x \in \mathbb Z^d$ satisfying
--   3499469\prod_i |(A x)_i| \cdot \prod_{p \in S}\prod_i \|(B_p x)_i\| \;\le\; \|x\|^{-\varepsilon}3499469
--   lies, as a rational vector, in some member of $U$; here $\|x\|$ is the supremum of the $|x_j|$, the $|\cdot|$ on the left is the complex absolute value and the $\|\cdot\|$ on $\overline{\mathbb Q_p}$ is its norm.
--
--   Source: OpenAI's openai/math, result family 382, comparator challenge `lean/ComparatorChallenges/CurvePeriodSubspace.lean` at commit 0a7d702 (Apache License 2.0), the theorem `integer_subspace`, published here verbatim apart from its docstring ("For integer vectors, the threshold is a negative power of the sup norm. The coefficients at infinity are curve periods and those at finite places are algebraic."). No preprint of the family states this result: the eight preprints that [lean/docs/382.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) lists were searched in their LaTeX sources and none contains it, so the quotation above, from that Lean scope description, is the only account of it by OpenAI.
-- source:
--   OpenAI Math Release (December 12, 2026), result family 382, Lean scope description https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md (scope: subspace theorem for integer vectors); comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/CurvePeriodSubspace.lean, Apache License 2.0

import Definitions.hex_12.hex_e0.Def_OAICurvePeriodField
import Definitions.hex_42.hex_8d.Def_OAICurvePeriodHeights
import Mathlib.NumberTheory.Padics.Complex

namespace OAI.NumberTheory.Transcendence.CurvePeriods

theorem integer_subspace (S : Finset Nat.Primes) (d : Type) [Fintype d]
    (hd : 2 ≤ Fintype.card d) (A : Matrix d d ℂ) (B : ∀ p : S, Matrix d d (PadicAlgCl p.val.val))
    (ha : LinearIndependent ℂ A.row)
    (hb : ∀ p, LinearIndependent (PadicAlgCl p.val.val) (B p).row)
    (hA : ∀ i j, A i j ∈ curvePeriodField)
    (hB : ∀ p i j, IsAlgebraic ℚ (B p i j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset (Submodule ℚ (d → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
        (∏ i, ‖A.mulVec (fun j => x j) i‖) *
          (∏ p : S, ∏ i, ‖(B p).mulVec (fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ W ∈ U, (fun j => (x j : ℚ)) ∈ W := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods

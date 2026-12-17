-- Prove2me | Theorems.hex_1b.hex_60.Thm_Sublemma_MO_mo_83769
-- name    : Sublemma.MO.mo_83769
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:16.824065+00:00
-- url     : https://prove2.me/theorems/1b6008a8-cc29-5c8a-a46b-14c8f4707abd
-- title:
--   Pro-algebraic completion of the free semigroup on one generator
-- statement:
--   # Pro-algebraic completion of the free semigroup on one generator
--
--   Source: https://mathoverflow.net/questions/83769 (Benjamin Steinberg, 2011-12-18; CC BY-SA).
--   Credit: @Toolbloxindex
--
--   Is it true that the underlying semigroup of the pro-algebraic completion of $\mathbb N^+$ can be described as $\mathbb N^+\sqcup G$ where $G$ is the pro-algebraic completion of the additive group of integers, where adding an element of $\mathbb N^+$ to an element of $G$ is done by first identifying an element of $\mathbb N^+$ with its copy in $\mathbb Z\subseteq G$? The proposed description is an isomorphism of semigroups, with the original operation on each summand.
--
--   Conventions: The ground field is an arbitrary algebraically closed field, of any characteristic.
--   The additive semigroups of positive naturals `ℕ+` and integers `ℤ` use Mathlib's `Multiplicative`
--   type tag, so multiplication in Lean means addition in the question. Positive naturals start at one.
--   Affine algebraic semigroups are polynomial zero loci in `Fin n → K` for finite `n : ℕ`, with
--   associative polynomial multiplication. Regular maps have polynomial coordinates. The completion
--   is the inverse limit on ground-field points of all affine algebraic semigroups marked by a
--   semigroup homomorphism from the discrete source, with marking-preserving regular homomorphisms
--   as transitions. Mathlib's `Subsemigroup` and `MulHom.eqLocus` give the compatible families with
--   pointwise multiplication. For the integer completion, the same limit uses only affine algebraic
--   groups, whose inversion is regular. An integer maps to the family obtained by evaluating all
--   markings at that integer. The disjoint union is Lean's `Sum`, and the mixed products use the
--   canonical image of the corresponding integer in the group summand.
--
--   Not stated here: The analogous descriptions for profinite semigroups and free monogenic compact
--   semigroups.
-- source:
--   https://mathoverflow.net/questions/83769 (Benjamin Steinberg, 2011-12-18; CC BY-SA).

import Mathlib
import Definitions.hex_2e.hex_4a.Def_Sublemma_Rem_mo_83769

set_option autoImplicit false

open Problem
universe u v

namespace Sublemma.MO
theorem mo_83769 : ∀ (K : Type u) [Field K] [IsAlgClosed K],
    ∃ e : (Positive ⊕ integerCompletion K) ≃ positiveCompletion K,
      (∀ x y, e (disjointMul K x y) = e x * e y) := by sorry
end Sublemma.MO

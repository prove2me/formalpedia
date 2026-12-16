-- Prove2me | Theorems.hex_32.hex_73.Thm_OAI_NumberTheory_Vojta_truncated_height_inequality
-- name    : OAI.NumberTheory.Vojta.truncated_height_inequality
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:13:10.53404+00:00
-- url     : https://prove2.me/theorems/32736640-39cb-5762-8062-d40c92a2c7f3
-- title:
--   §1.1 — truncated Vojta inequality for arbitrary Weil heights and real tolerance
-- statement:
--   OpenAI, p. 2, after Theorem A: “With $O(1)$ in place of $C$ the conclusion holds for arbitrary Weil heights and every real $\varepsilon > 0$.” (It is the paper's reading of Theorem A's inequality (1.1) with an unspecified constant.)
--
--   The statement says: for every number field $K$ and every smooth, proper, integral scheme $X$ over $K$, every ideal sheaf $D$ with étale-local normal crossings (`HasNormalCrossings`), every big line bundle $A$, every counting model $M$ (a finite set of excluded finite places and a proper model of $X$ over the corresponding integers), every integer $r \ge 1$ and every real $\varepsilon > 0$, there is a closed proper subset $Z$ of $X$ containing the support of $D$ such that the following holds. For all functions $h_{KD}$ and $h_A$ on the algebraic points of $X$ which are Weil heights for the log canonical bundle `logCanonicalBundle π D` and for $A$ (`Weil`: equal, up to a bounded error, to the height computed from some model, stalk coordinates and Hermitian metric), there is a real $C$ such that for every algebraic point $x$ whose closed point is outside $Z$ and every minimal field of definition $F$ of $x$ (`FieldOfDefinition`) of degree at most $r$ over $K$, $h_{KD}(x) \le d(F) + \mathrm{count}_M(D, x) + \varepsilon h_A(x) + C$, where $d(F)$ is the normalized logarithmic discriminant and the count is taken for the support of $D$ at the point over $F$ (each prime counted once).
--
--   The set $Z$ is chosen before the heights, and $C$ after them; so $Z$ does not depend on the heights, which is stronger than the paper, whose exceptional set may depend on all the fixed data. The statement has no algorithm and no condition on the heights beyond being Weil heights, so $C$ is an unspecified real, in contrast with the integer $C$ of Theorem A.
--
--   **Formalization note.** The log canonical bundle is given by a choice operator: `logCanonicalBundle π D` is a bundle isomorphic to the tensor product of a canonical bundle and a line bundle of $D$ when one exists, and an arbitrary sheaf otherwise. That one exists for a smooth integral $X$ and a divisor with normal crossings is a standard fact that the statement does not prove; granting it, the heights $h_{KD}$ are heights of the log canonical bundle $K_X + D$ of the paper. The divisor $D$ is an ideal sheaf, and the count uses its support, so each prime is counted once as in the paper.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri–Lang, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf, p. 2, §1.1, after Theorem A; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/TruncatedVojta.lean (result family 383), Apache License 2.0

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Definitions.hex_61.hex_1f.Def_VojtaTruncated

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace OAI.NumberTheory.Vojta

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial in
theorem truncated_height_inequality :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C := by
  sorry

end OAI.NumberTheory.Vojta

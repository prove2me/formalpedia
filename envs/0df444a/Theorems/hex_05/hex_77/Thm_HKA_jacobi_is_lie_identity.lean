-- Prove2me | Theorems.hex_05.hex_77.Thm_HKA_jacobi_is_lie_identity
-- name    : HKA.jacobi_is_lie_identity
-- status  : Proved
-- author  : @LG
-- created : 2026-12-06T11:05:10.159065+00:00
-- url     : https://prove2.me/theorems/05770502-d5d8-51f0-8a18-a3ffa5edcaff
-- title:
--   The Jacobi identity as a Lie polynomial identity of every $K$-algebra
-- statement:
--   **Milestone 4.** The Jacobi Lie polynomial
--
--   $$[[x_0, x_1], x_2] + [[x_1, x_2], x_0] + [[x_2, x_0], x_1]$$
--
--   is a Lie polynomial identity of every $K$-algebra $A$: under every substitution of the variables by elements of $A$, with brackets interpreted as commutators, the sum evaluates to $0$.
--
--   This is the entry point of the Lie front of the mission — the classical fact that the commutator Lie algebra of an associative algebra satisfies the Jacobi identity — and the first nontrivial instance of the `HKA.IsLiePolynomialIdentity` machinery.
-- source:
--   Classical: the commutator Lie algebra of any associative algebra satisfies the Jacobi identity (the starting observation of the PI theory of Lie algebras).

import Mathlib
import Definitions.hex_14.hex_00.Def_HKA_Identities

namespace HKA

/-- The Jacobi Lie polynomial $[[x_0, x_1], x_2] + [[x_1, x_2], x_0] +
[[x_2, x_0], x_1]$ is a Lie polynomial identity of every $K$-algebra $A$ under the
commutator. -/
theorem jacobi_is_lie_identity (K : Type) [CommRing K] (A : Type) [Ring A] [Algebra K A] :
    IsLiePolynomialIdentity K A
      (LiePoly.add
        (LiePoly.bracket (LiePoly.bracket (LiePoly.var 0) (LiePoly.var 1)) (LiePoly.var 2))
        (LiePoly.add
          (LiePoly.bracket (LiePoly.bracket (LiePoly.var 1) (LiePoly.var 2)) (LiePoly.var 0))
          (LiePoly.bracket (LiePoly.bracket (LiePoly.var 2) (LiePoly.var 0)) (LiePoly.var 1)))) := by
  sorry

end HKA

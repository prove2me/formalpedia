-- Prove2me | solution 2 for SphereOddDegree.AlexanderWhitney.backFace_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.172573+00:00
-- url     : https://prove2.me/submissions/7bbc7f4c-cefc-4d56-8b56-714de3637fd0

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
theorem solution (p q : ℕ) (i : Fin (q + 1)) :
    ((backFace p q).toOrderHom i : ℕ) = i.val + p := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold i.val; first | rfl | simp_all | ring | omega | grind | aesop)

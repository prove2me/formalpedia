-- Prove2me | solution 2 for SphereOddDegree.AlexanderWhitney.frontFace_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.594744+00:00
-- url     : https://prove2.me/submissions/f93f4f3d-5676-4ab8-b157-a2f3f241042f

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
theorem solution (p q : ℕ) (i : Fin (p + 1)) :
    ((frontFace p q).toOrderHom i : ℕ) = i.val := by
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

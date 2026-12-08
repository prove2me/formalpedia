-- Prove2me | solution 2 for SphereOddDegree.AlexanderWhitney.frontFace_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:11.693485+00:00
-- url     : https://prove2.me/submissions/60ecd583-19d7-4e71-8bde-1993bdc545fd

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
theorem solution (p q : ℕ) : ((frontFace p q).toOrderHom (Fin.last p) : ℕ) = p := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop

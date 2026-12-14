-- Prove2me | solution 2 for SphereOddDegree.cochainEval_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:27:33.326482+00:00
-- url     : https://prove2.me/submissions/277fc07d-7bf3-48fe-9696-c568036974ce

import Mathlib
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
theorem solution {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (s : R) (φ : singularCochainGroup R Z p) (τ : singularSimplices Z p) :
    cochainEval p (s • φ) τ = s * cochainEval p φ τ := by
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
  | (try unfold cochainEval; first | rfl | omega | ring | norm_num | simp_all | grind)

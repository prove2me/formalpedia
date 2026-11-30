-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.backFace_succ_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:57.203296+00:00
-- url     : https://prove2.me/submissions/d2d39f59-485d-461c-b56e-da505b30bbfb

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) :
    SimplexCategory.δ 0 ≫ backFace p (q + 1) = backFace p q ≫ SimplexCategory.δ 0 := by
  ext x : 3
  apply Fin.ext
  have hL : ((SimplexCategory.δ (0 : Fin (q + 2)) ≫ backFace p (q + 1)).toOrderHom x : ℕ)
      = x.val + 1 + p := by
    show ((backFace p (q + 1)).toOrderHom ((0 : Fin (q + 2)).succAbove x) : ℕ) = x.val + 1 + p
    rw [Fin.succAbove_zero, backFace_apply, Fin.val_succ]
  have hR : ((backFace p q ≫ SimplexCategory.δ (0 : Fin (p + q + 2))).toOrderHom x : ℕ)
      = x.val + p + 1 := by
    show ((0 : Fin (p + q + 2)).succAbove ((backFace p q).toOrderHom x) : ℕ) = x.val + p + 1
    rw [Fin.succAbove_zero, Fin.val_succ, backFace_apply]
  omega
end SphereOddDegree.AlexanderWhitney

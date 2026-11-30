-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isCoherent_tensor_of_invertible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:51:13.570848+00:00
-- url     : https://prove2.me/submissions/33c3fca9-1cf4-46ec-8e5f-f0b1334034de

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
import Theorems.hex_b2.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_tensorBasisMap_smul
import Theorems.hex_75.hex_53.Thm_GroundTheory_Arith_SchemeCoh_tensorBasisMap_bijective
import Theorems.hex_47.hex_79.Thm_GroundTheory_Arith_SchemeCoh_exists_affineCover_basis
import Theorems.hex_d4.hex_27.Thm_GroundTheory_Arith_SchemeCoh_iSup_eq_top_of_self_mem
import Theorems.hex_b8.hex_d8.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_tensor_of_invertible
import Theorems.hex_8d.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_of_affineCover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {M M' L : X.Modules} {U V : X.Opens} {s : ((preMod X).obj L).obj (op U)}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {M : X.Modules} (hM : IsCoherent M)
    (hL : IsInvertibleSheaf L) : IsCoherent (M ⊗ L) := by
  have := hM.1
  have := isQuasicoherent_tensor_of_invertible M hL
  obtain ⟨V, s, hV, hx, hs⟩ := exists_affineCover_basis hL
  refine isCoherent_of_affineCover (M ⊗ L) V hV (iSup_eq_top_of_self_mem hx) fun i => ?_
  have := hM.2 (V i) (hV i)
  let e : Γ(M, V i) →ₗ[Γ(X, V i)] Γ(M ⊗ L, V i) :=
    { toFun := tensorBasisMap M L (s i) le_rfl
      map_add' := map_add _
      map_smul' := tensorBasisMap_smul le_rfl }
  exact Module.Finite.of_surjective e (tensorBasisMap_bijective (hs i) le_rfl).2
end GroundTheory.Arith.SchemeCoh

-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.zeroL_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:29:13.673236+00:00
-- url     : https://prove2.me/submissions/a5a10049-ec75-4c2d-8dfb-548714affb2d

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Theorems.hex_f7.hex_32.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_zeroL_cls
import Theorems.hex_a8.hex_f7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_cochain_ext
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
attribute [local instance] algebraOfOver
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution {k : ℤ} : Function.Injective (zeroL (A := A) (n := n) k) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨σ, hσ, rfl⟩ := exists_cls c
  rw [zeroL_cls] at hc
  have : σ = 0 := cochain_ext fun j => by
    rw [lval_eq_of_cocycle σ hσ j (fun _ => 0), hc, lval_zero]
  subst this
  exact cls_zero
end GroundTheory.Arith.SchemeCoh.ProjSpace

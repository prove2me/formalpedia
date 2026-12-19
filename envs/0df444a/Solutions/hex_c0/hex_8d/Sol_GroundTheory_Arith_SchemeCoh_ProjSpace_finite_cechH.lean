-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.finite_cechH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T23:56:04.555103+00:00
-- url     : https://prove2.me/submissions/4fe97f12-ca44-42c8-9846-c4f761e3b9be

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Theorems.hex_a6.hex_8e.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_cechH_top
import Theorems.hex_07.hex_a1.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_cechH_zero
import Theorems.hex_ad.hex_90.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_cechH_of_gt
import Theorems.hex_1e.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_cechH_of_lt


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
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
attribute [local instance] algebraOfOver
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
private theorem p2mOriginalCandidate (k : ℤ) (p : ℕ) : Module.Finite A (cechH (twistAb A n k) (cover A n) p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact finite_cechH_zero k
  rcases lt_trichotomy p n with h | rfl | h
  · have := subsingleton_cechH_of_lt (A := A) (k := k) hp h
    infer_instance
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact finite_cechH_top k m
  · have := subsingleton_cechH_of_gt (A := A) (k := k) h
    infer_instance

private abbrev p2mClaim : Prop := type_of% (@p2mOriginalCandidate.{u})
theorem _root_.solution : @p2mClaim.{u} := @p2mOriginalCandidate.{u}

end GroundTheory.Arith.SchemeCoh.ProjSpace

-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_ProjHom_isUnit___appTop_b013236f49ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:17:36.830096+00:00
-- url     : https://prove2.me/submissions/4772e182-6e69-4e95-bde3-9ad9d3973ed0

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Theorems.hex_d9.hex_b8.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_isUnit_of_basicOpen_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
open GroundTheory.Arith.SchemeCoh.ProjHom
variable {X : Scheme.{u}}
variable (f : A →+* Γ(X, ⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
namespace GroundTheory.Arith.SchemeCoh.ProjHom
theorem _root_.solution (x : Γ(X, ⊤)) : IsUnit ((X.basicOpen x).ι.appTop x) := by
  apply isUnit_of_basicOpen_eq_top
  change ((X.basicOpen x).toScheme).basicOpen ((X.basicOpen x).ι.app ⊤ x) = ⊤
  rw [← Scheme.preimage_basicOpen]
  exact Scheme.Opens.ι_preimage_self _
end GroundTheory.Arith.SchemeCoh.ProjHom

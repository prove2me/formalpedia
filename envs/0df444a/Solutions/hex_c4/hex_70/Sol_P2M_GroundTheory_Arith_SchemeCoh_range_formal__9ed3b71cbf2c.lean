-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_range_formal__9ed3b71cbf2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:59:29.016573+00:00
-- url     : https://prove2.me/submissions/1334f248-28f6-4d0b-aed4-4c20cb833a7b

import Mathlib
import Definitions.hex_4b.hex_70.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdealMul
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_57.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalTower
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_64.hex_f6.Thm_P2M_GroundTheory_Arith_SchemeCoh_H___map_g_ddac18c3408a
import Theorems.hex_78.hex_53.Thm_P2M_GroundTheory_Arith_SchemeCoh_H_exact__598dfd24061d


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (F : X.Modules) (q : ℕ)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (n : ℕ) :
    LinearMap.range (formalι I F q n) = LinearMap.ker (formalπ I F q n) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply Subtype.ext
    exact H.δ_map_g (shortExact_abSC_quotPow I F n) rfl h
  · intro hy
    have hy' : formalδ I F q n y = 0 := congrArg Subtype.val hy
    obtain ⟨h, rfl⟩ := H.exact₃ (shortExact_abSC_quotPow I F n) rfl y hy'
    exact ⟨Submodule.Quotient.mk h, rfl⟩
end GroundTheory.Arith.SchemeCoh

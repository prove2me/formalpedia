-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn.of_isZero_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:11:46.945326+00:00
-- url     : https://prove2.me/submissions/4572f090-68ee-40bd-94fb-82353bb76858

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Theorems.hex_cf.hex_69.Thm_GroundTheory_Arith_SchemeCoh_eq_zero_of_isZero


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
open scoped ZeroObject
universe w' u
noncomputable section
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.Scheme GroundTheory.Arith.SchemeCoh.Scheme.Modules GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
namespace GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
theorem _root_.solution {F : X.Modules} {T : Set X}
    (h : ∀ U : X.Opens, Disjoint (U : Set X) T →
      IsZero ((Scheme.Modules.restrictFunctor U.ι).obj F)) :
    Scheme.Modules.SupportedIn F T := by
  intro U hU s
  have hE : U.ι ''ᵁ (U.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_idem U
  have h0 : F.presheaf.map (eqToHom hE).op s = 0 :=
    eq_zero_of_isZero (h U hU) (U.ι ⁻¹ᵁ U) _
  have hinv : F.presheaf.map (eqToHom hE.symm).op (F.presheaf.map (eqToHom hE).op s) = s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [← hinv, h0, map_zero]
end GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn

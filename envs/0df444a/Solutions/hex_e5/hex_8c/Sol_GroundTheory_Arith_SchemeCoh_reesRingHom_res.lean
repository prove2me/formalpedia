-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.reesRingHom_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:43:35.980083+00:00
-- url     : https://prove2.me/submissions/a04a1677-fd13-4e48-8963-e16be245f405

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Theorems.hex_9a.hex_e2.Thm_GroundTheory_Arith_SchemeCoh_resS_reesInr
import Theorems.hex_29.hex_66.Thm_GroundTheory_Arith_SchemeCoh_resS_prApp
import Theorems.hex_36.hex_1d.Thm_GroundTheory_Arith_SchemeCoh_IsBaseChangeAt_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_8e.hex_e4.Thm_GroundTheory_Arith_SchemeCoh_isPushout_rees
import Theorems.hex_b8.hex_10.Thm_GroundTheory_Arith_SchemeCoh_reesRingHom_inl
import Theorems.hex_4d.hex_65.Thm_GroundTheory_Arith_SchemeCoh_reesRingHom_inr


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
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V V' : X.Opens} (hle : V' ≤ V)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (s : Γ(reesScheme I X, reesPr I X ⁻¹ᵁ V)) :
    reesRingHom hV' (resS I hle s) = (reesRingHom hV s).map (resO hle) := by
  have h := (isPushout_rees (I := I) hV).hom_ext
    (k := CommRingCat.ofHom ((reesRingHom hV').comp (resS I hle)))
    (l := CommRingCat.ofHom ((Polynomial.mapRingHom (resO hle)).comp (reesRingHom hV)))
    (by
      refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
      change reesRingHom hV' (resS I hle ((reesPr I X).app V c)) =
        (reesRingHom hV ((reesPr I X).app V c)).map (resO hle)
      rw [resS_prApp, reesRingHom_inl, reesRingHom_inl, Polynomial.map_C])
    (by
      refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
      change reesRingHom hV' (resS I hle (reesInr I V r)) =
        (reesRingHom hV (reesInr I V r)).map (resO hle)
      rw [resS_reesInr, reesRingHom_inr, reesRingHom_inr, Polynomial.map_map]
      congr 1
      exact RingHom.ext fun a => (algV_res hle a).symm)
  exact congrArg (fun f : Γ(reesScheme I X, reesPr I X ⁻¹ᵁ V) ⟶
    CommRingCat.of (Polynomial Γ(X, V')) => f.hom s) h
end GroundTheory.Arith.SchemeCoh

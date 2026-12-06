-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.finite_reesCech
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:28:11.235806+00:00
-- url     : https://prove2.me/submissions/d4276340-e99c-4d8b-a3ab-83fd8deabcb4

import Mathlib
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_84.hex_d0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesCech
import Theorems.hex_3d.hex_75.Thm_GroundTheory_Arith_SchemeCoh_exists_reesCech_addEquiv
import Theorems.hex_98.hex_97.Thm_GroundTheory_Arith_SchemeCoh_finite_H_of_isProper
import Theorems.hex_bf.hex_9b.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_reesSheaf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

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
universe w u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}} [X.Over (Spec (.of A))]
  (F : X.Modules)
variable {ι : Type w} (𝔘 : ι → X.Opens) (p : ℕ)
variable [IsNoetherianRing A] [IsProper (X ↘ Spec (.of A))] {F} (hF : IsCoherent F)
  (hU : iSup 𝔘 = ⊤) (hUaff : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a)))
include hF hU hUaff
theorem solution :
    @Module.Finite (reesAlgebra I) (cechH (reesPre I F) 𝔘 p) _ _ (reesCechModule I F 𝔘 p) := by
  let := reesCechModule I F 𝔘 p
  obtain ⟨e, he⟩ := exists_reesCech_addEquiv I 𝔘 p hF hU hUaff
  have := finite_H_of_isProper (A := reesAlgebra I) (reesSheaf I F) (isCoherent_reesSheaf hF) p
  exact Module.Finite.equiv (e.toLinearEquiv fun r x => he r x).symm

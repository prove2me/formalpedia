-- Prove2me | solution 3 for Neutral.B1.equivariant_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:44:42.596398+00:00
-- url     : https://prove2.me/submissions/ba963c4a-0f1c-4a2d-9861-470f30407b06

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Representation
open Neutral Neutral.B1
theorem solution {R Γ M : Type*} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M]
    (rho : Representation R Γ M) (c : R) :
    ∀ g m, (c • LinearMap.id : M →ₗ[R] M) (rho g m) = rho g ((c • LinearMap.id : M →ₗ[R] M) m) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Formalism.L2.SG.Pf.span_image_E
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:02.87705+00:00
-- url     : https://prove2.me/submissions/31b53ee5-07c8-4095-a4c6-129595a3293f

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V)
theorem solution (s : Set S.V) :
    (Submodule.span E s).map (β : S.V →ₗ[E] S.V) = Submodule.span E (β '' s) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

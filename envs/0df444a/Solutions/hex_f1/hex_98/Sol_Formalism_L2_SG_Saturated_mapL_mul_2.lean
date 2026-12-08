-- Prove2me | solution 2 for Formalism.L2.SG.Saturated.mapL_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:28:46.632837+00:00
-- url     : https://prove2.me/submissions/065426e0-d1fa-4075-8a5a-12afdaa6848c

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem solution (β γ : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    {T : E} (F : LFlag S r T) :
    mapL (β * γ) (Subgroup.mul_mem _ hβ hγ) F = mapL β hβ (mapL γ hγ F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

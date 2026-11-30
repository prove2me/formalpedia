-- Prove2me | solution 1 for Formalism.L2.SG.TermDef.const_of_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:50:57.806286+00:00
-- url     : https://prove2.me/submissions/5a929c67-7772-4553-8767-50ef3c8d1f0f

import Mathlib
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermDef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (P : LFlag S r T' → Prop)
variable {Λ F P}
namespace Formalism.L2.SG.TermDef
theorem _root_.solution {β : Sort*} (f : Carrier P → β) (hf : ∀ x y, Rel Λ F P x y → f x = f y)
    {x y : Carrier P} (h : mk Λ F P x = mk Λ F P y) : f x = f y := by
  exact congrArg (Quot.lift f hf) h
end Formalism.L2.SG.TermDef

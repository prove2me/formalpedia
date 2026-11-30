-- Prove2me | solution 1 for Formalism.L2.SG.TermDef.isGen_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:30:28.952771+00:00
-- url     : https://prove2.me/submissions/935faab7-144d-4852-8ce8-c8731c8ad148

import Mathlib
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Theorems.hex_fe.hex_f4.Thm_Formalism_L2_SG_TermDef_const_of_mk
import Theorems.hex_68.hex_90.Thm_Formalism_L2_SG_TermDef_rep_mk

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
theorem _root_.solution (g : ℕ) (hR : GenFun Λ F P g) (x : Carrier P) :
    IsGen Λ F P g (mk Λ F P x) ↔ IsGeneric Λ g F x.1 := by
  unfold IsGen
  constructor
  · rintro ⟨F', ⟨h, e⟩, hr⟩
    have e' := const_of_mk (fun y : Carrier P => IsGeneric Λ g F y.1) (fun a b r => propext (hR a b r)) e
    exact cast e' hr
  · intro hr
    exact ⟨x.1, rep_mk x, hr⟩
end Formalism.L2.SG.TermDef

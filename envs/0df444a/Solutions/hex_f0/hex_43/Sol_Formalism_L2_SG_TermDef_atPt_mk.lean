-- Prove2me | solution 1 for Formalism.L2.SG.TermDef.atPt_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:20:32.456072+00:00
-- url     : https://prove2.me/submissions/efc794a7-939e-4317-9c46-1a7e849e3043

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
theorem _root_.solution (hG : GFun Λ F P) (hC : CellFun Λ F P) (x : Carrier P) (w : Point E (r + 1)) :
    AtPt Λ F P (mk Λ F P x) w ↔ Gval F x.1 ≠ 0 ∧ IsInCell (ZhatOM (ZhatL F x.1)) w := by
  unfold AtPt
  constructor
  · rintro ⟨F', ⟨h, e⟩, hg, hc⟩
    have e1 := const_of_mk (fun y : Carrier P => Gval F y.1) hG e
    have e2 := const_of_mk (fun y : Carrier P => IsInCell (ZhatOM (ZhatL F y.1)) w)
      (fun a b r => propext (hC a b r w)) e
    exact ⟨fun h0 => hg (e1.trans h0), cast e2 hc⟩
  · rintro ⟨hg, hc⟩
    exact ⟨x.1, rep_mk x, hg, hc⟩
end Formalism.L2.SG.TermDef

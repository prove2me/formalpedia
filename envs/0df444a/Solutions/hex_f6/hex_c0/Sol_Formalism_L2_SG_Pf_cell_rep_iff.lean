-- Prove2me | solution 1 for Formalism.L2.SG.Pf.cell_rep_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:04:15.527149+00:00
-- url     : https://prove2.me/submissions/7489c6e3-15bd-4c88-97c4-040dd77a7dad

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_fe.hex_f4.Thm_Formalism_L2_SG_TermDef_const_of_mk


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {P : LFlag S r T' → Prop}
    (hC : CellFun Λ F P) {t : TermQ Λ F P} {F₁ F₂ : LFlag S r T'} (h₁ : TermDef.Rep Λ F P t F₁)
    (h₂ : TermDef.Rep Λ F P t F₂) (w : Point E (r + 1)) :
    IsInCell (ZhatOM (ZhatL F F₁)) w ↔ IsInCell (ZhatOM (ZhatL F F₂)) w := by
  obtain ⟨p₁, e₁⟩ := h₁
  obtain ⟨p₂, e₂⟩ := h₂
  have := const_of_mk (fun y : Carrier P => IsInCell (ZhatOM (ZhatL F y.1)) w)
    (fun a b hab => propext (hC a b hab w)) (e₁.trans e₂.symm)
  exact Iff.of_eq this
end Formalism.L2.SG.Pf

-- Prove2me | solution 1 for GlobalTheory.T.polFan_exists_marked_form_in_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:32:22.057528+00:00
-- url     : https://prove2.me/submissions/7bc83c97-09ee-4c50-96dc-c9abb3ebcc91

import Mathlib
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExistsMarkedFormInCell
import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_b2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExistsMarkedFormInCellStatement
import Theorems.hex_8d.hex_21.Thm_GlobalTheory_PolFan_Mark_exists_isMarked_inRCone
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (ψ lab : InvFun (𝓞 E)) (i : ℕ), (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) → IsPolyFan H.bar q ψ → IsCarrierDim H.bar q ψ lab → ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∀ (m : ℕ) (v : Fin m → LinearMap.BilinForm ℤ X), IsCell H.bar ψ v → ∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → InRCone v β → lab.evalZ β = ((i + 1 : ℕ) : ℝ) → ∃ β₀ : LinearMap.BilinForm ℤ X, IsMarked H.bar ψ lab i X β₀ ∧ InRCone v β₀ := by
  first | exact @GlobalTheory.PolFan.Mark.exists_isMarked_inRCone | exact GlobalTheory.PolFan.Mark.exists_isMarked_inRCone | (intros; apply GlobalTheory.PolFan.Mark.exists_isMarked_inRCone <;> assumption)
end _root_.GlobalTheory.T

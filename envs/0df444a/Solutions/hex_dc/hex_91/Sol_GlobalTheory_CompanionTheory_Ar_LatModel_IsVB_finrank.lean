-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.IsVB_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:25.610205+00:00
-- url     : https://prove2.me/submissions/38f4ecbc-1140-4a1e-b63b-6fb8908305c3

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution {L : Lat ξ E} {r : ℕ} {V : Submodule Ω E} (h : L.IsVB r V) :
    Module.finrank Ω V = r := by
  obtain ⟨U, hU, b, rfl, hb⟩ := h ⟨genPt ξ, specializes_rfl⟩ trivial
  rw [finrank_span_eq_card (hb _ trivial hU).1, Fintype.card_fin]
end GlobalTheory.CompanionTheory.Ar.LatModel

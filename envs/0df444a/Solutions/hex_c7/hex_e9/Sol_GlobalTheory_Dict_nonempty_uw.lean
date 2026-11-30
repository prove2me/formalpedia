-- Prove2me | solution 1 for GlobalTheory.Dict.nonempty_uw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:32:57.240802+00:00
-- url     : https://prove2.me/submissions/73d0affb-86c5-42fc-b118-f49673af9527

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Dict
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Dict
theorem _root_.solution {σ : c.F →+* ℂ} {U : Unf Xo c σ r} (h : IsUnf U) : Nonempty (UW U) := by
  unfold Formalism.L2.PjFree.IsUnf at h
  obtain ⟨-, -, -, -, -, g, e, F, ik, φ, hisom, hpt⟩ := h
  exact ⟨{ g := g, e := e, F := F, ik := ik, φ := φ, isom := hisom, pt := hpt }⟩
end GlobalTheory.Dict

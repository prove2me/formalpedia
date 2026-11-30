-- Prove2me | solution 1 for GlobalTheory.CM.Test.exists_root_of_splits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:56:51.780449+00:00
-- url     : https://prove2.me/submissions/914a4b8f-88ea-4b5e-a20f-1c9494658485

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CM.Test
theorem _root_.solution (H : Host E) (h : Splits E K) : ∃ ρ : 𝓞 K, ρ ^ 2 = -(H.d : 𝓞 K) := by
  have h' : Nat.card (𝓞 E →+* 𝓞 K) = Module.finrank ℚ E := h
  have hpos : 0 < Nat.card (𝓞 E →+* 𝓞 K) := by
    rw [h']
    exact Module.finrank_pos
  obtain ⟨τ⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨τ H.rt, by rw [← map_pow, H.rt_sq, map_neg, map_natCast]⟩
end GlobalTheory.CM.Test

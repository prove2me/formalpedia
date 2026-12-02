-- Prove2me | solution 1 for GlobalTheory.FJCheck.one_not_mem_SS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:38:24.9097+00:00
-- url     : https://prove2.me/submissions/adf1594f-b742-44d9-bd6d-f12b7c97c6b1

import Mathlib
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a2.hex_42.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_MemSSgtOfZeroOnDom
import Theorems.hex_38.hex_73.Thm_GlobalTheory_FJCheck_fj_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FJCheck
open ReciprocityTheory.ChartRestriction.G.FD NumberField MeasureTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.FJCheck
theorem _root_.solution {ξ : Fin r → E} (hξ : X.IsIso ξ) (hd : X.dom.Nonempty) :
    (fun _ => 1) ∉ X.SS 0 := by
  obtain ⟨x, hx⟩ := hd
  intro h
  have := h.2 ξ hξ x hx
  rw [fj_one] at this
  exact one_ne_zero this
end GlobalTheory.FJCheck

-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PolynomialValuationLemmas.QQ_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:27:37.699936+00:00
-- url     : https://prove2.me/submissions/556fb2f3-b24c-4c3f-b4cb-0e8c87d3ec20

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.PolynomialValuationLemmas
theorem _root_.solution {l l' : O} (h : l' ∣ l) {x : PowerSeries O} {d : ℕ} (hx : Prim.QQ l x d) :
    Prim.QQ l' x d := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨v, a, hv, hx⟩ := hx
  exact ⟨v, C c * a, hv, by rw [hx, map_mul, mul_assoc]⟩
end Formalism.ExponentWindows.E.PolynomialValuationLemmas

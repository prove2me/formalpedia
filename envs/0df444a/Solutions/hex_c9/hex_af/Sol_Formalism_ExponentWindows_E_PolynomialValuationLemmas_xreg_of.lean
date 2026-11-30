-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PolynomialValuationLemmas.xreg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:46:54.866828+00:00
-- url     : https://prove2.me/submissions/e46181c8-2654-45ea-acc4-ed950765d3fe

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
variable {B : Base O} {n : ℕ} {V₀ : Type} [AddCommGroup V₀] [Module (PowerSeries O) V₀]
namespace Formalism.ExponentWindows.E.PolynomialValuationLemmas
theorem _root_.solution (L₀ : Lat B n V₀) (e₀ : V₀) (hU : IsUnitObj L₀ e₀) : L₀.XReg := by
  intro i v hv hX
  rw [hU.1 i, Submodule.mem_span_singleton] at hv
  obtain ⟨a, rfl⟩ := hv
  rw [smul_smul] at hX
  have ha : X * a = 0 := hU.2.2 _ hX
  have ha0 : a = 0 := by
    ext n
    have h1 := congrArg (PowerSeries.coeff (n + 1)) ha
    rwa [PowerSeries.coeff_succ_X_mul, map_zero] at h1
  rw [ha0, zero_smul]
end Formalism.ExponentWindows.E.PolynomialValuationLemmas

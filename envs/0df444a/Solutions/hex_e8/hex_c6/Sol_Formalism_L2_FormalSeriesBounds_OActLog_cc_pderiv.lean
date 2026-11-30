-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActLog.cc_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:10:47.194056+00:00
-- url     : https://prove2.me/submissions/4034910e-0269-4ff7-9dc5-26011d34a5fe

import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActLog
open PartialDerivEval LogEx
variable {C : Type} [Field C] [CharZero C] {d : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActLog
theorem _root_.solution {σ : Type} (i : σ) (f : MvPowerSeries σ C) :
    constantCoeff (pderiv C i f) = coeff (Finsupp.single i 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  simp
end Formalism.L2.FormalSeriesBounds.OActLog

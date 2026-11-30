-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_expS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:00:07.738394+00:00
-- url     : https://prove2.me/submissions/bbfbd6ca-c752-4cb7-8661-4ffdd08ba42b

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_ce.hex_f8.Thm_Formalism_G_LogCR_pderiv_psubst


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
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution {n : ℕ} {g : PS C n dd} (hg : constantCoeff g = 0) (q : Fin n × Fin dd) :
    pderiv C q (FB.expS C g) = FB.expS C g * pderiv C q g := by
  unfold FB.expS; rw [Formalism.G.LogCR.pderiv_psubst hg, PowerSeries.derivative_exp]
end Formalism.L2.FormalSeriesBounds.PartialDerivEval

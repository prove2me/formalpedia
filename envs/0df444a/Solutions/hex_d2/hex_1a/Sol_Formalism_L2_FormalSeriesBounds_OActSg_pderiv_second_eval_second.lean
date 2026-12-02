-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSg.pderiv_second_eval_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:05:05.050159+00:00
-- url     : https://prove2.me/submissions/5c52b982-ba6f-4e60-ba9c-63291ec7c85b

import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
import Theorems.hex_42.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_eval_single
import Theorems.hex_21.hex_be.Thm_Formalism_L2_FormalSeriesBounds_LogEx_sum_d_pt_self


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
open Formalism.L2.FormalSeriesBounds.OActSg
open PartialDerivEval LogEx OActLog
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActSg
theorem _root_.solution (f : PS C 1 dd) (i : Fin dd) :
    pderiv C ((1 : Fin 2), i) (ev (n := 2) ![pt C dd 1] f) = ev (n := 2) ![pt C dd 1] (pderiv C ((0 : Fin 1), i) f) := by
  rw [pderiv_eval_single (pt C dd 1) (coordinate_point_constantCoeff 1), sum_d_pt_self]
end Formalism.L2.FormalSeriesBounds.OActSg

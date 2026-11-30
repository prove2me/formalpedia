-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.wdeg_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:43:03.528163+00:00
-- url     : https://prove2.me/submissions/5adb4f2b-ce7c-46f2-babc-7df73393491e

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_0c.hex_5a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_map_p
import Theorems.hex_16.hex_2b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_dist_of_map_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (s : ℕ) : wdeg (P.p s) = l ^ s := by
  obtain ⟨w, hw, hs⟩ := P.map_p s
  exact (ContPA.dist_of_map_eq hw _ hs).2
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries

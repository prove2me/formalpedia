-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.first_partial_unit_constantCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:21:01.984711+00:00
-- url     : https://prove2.me/submissions/0b353c19-8ac9-47f4-b46f-6cb8ce3807e3

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_a3.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_constant_zero_multiplication_triple
import Theorems.hex_72.hex_94.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constantCoeff_ev
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution (Y : FBChart C V O dd) (n : ℕ) : constantCoeff (p1 Y n) = 1 := by
  unfold p1
  rw [constantCoeff_ev (constant_zero_multiplication_triple Y n)]
  have h0 : Z0 (![0, pt C (n := 2) dd 0, pt C (n := 2) dd 1] : Fin 3 → Pt C 2 dd) := fun k j => by
    fin_cases k
    · exact map_zero _
    · exact z0_pt 0 j
    · exact z0_pt 1 j
  have := congrArg constantCoeff Y.B.cocycleLeft_zero_fst
  rw [constantCoeff_ev h0, map_one] at this
  exact this
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality

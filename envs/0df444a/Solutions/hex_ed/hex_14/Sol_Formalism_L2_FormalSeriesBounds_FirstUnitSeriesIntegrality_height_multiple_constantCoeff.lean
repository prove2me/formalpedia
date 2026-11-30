-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.height_multiple_constantCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:58:38.514032+00:00
-- url     : https://prove2.me/submissions/dfdd9e96-056a-4b27-9059-bb3813dcf7a7

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_01.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_constant_zero_double_multiplication_pair
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_af.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_h_const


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
theorem _root_.solution (Y : FBChart C V O dd) (n : ℕ) : constantCoeff (gg Y n) = 0 :=
  const_ev (constant_zero_double_multiplication_pair Y n) (h_const Y)
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality

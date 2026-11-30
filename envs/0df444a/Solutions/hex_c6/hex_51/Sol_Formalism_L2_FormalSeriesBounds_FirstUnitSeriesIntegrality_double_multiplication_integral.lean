-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.double_multiplication_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:20:24.610942+00:00
-- url     : https://prove2.me/submissions/68e35c19-55ea-47eb-ae50-24cc5e5a2ec6

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_37.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_mulL_int
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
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
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution {V : VF C} (G : FGLaw C dd) (hF : ∀ i, IntS V (G.F i)) (n : ℕ) (i : Fin dd) :
    IntS V (mm2 G n i) :=
  intS_ev (fun k j => by fin_cases k; exact z0_pt 0 j) (fun k j => by fin_cases k; exact intS_X _)
    (mulL_int G hF n i)
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality

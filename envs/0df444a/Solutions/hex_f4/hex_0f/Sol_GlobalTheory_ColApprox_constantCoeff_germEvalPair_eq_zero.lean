-- Prove2me | solution 1 for GlobalTheory.ColApprox.constantCoeff_germEvalPair_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:36.238153+00:00
-- url     : https://prove2.me/submissions/02587be1-281c-48e3-8508-55e2f69fe437

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
import Theorems.hex_2b.hex_7e.Thm_GlobalTheory_ColApprox_nc2
import Theorems.hex_8a.hex_63.Thm_GlobalTheory_ChartBilin_nc2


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
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}
namespace GlobalTheory.ColApprox
theorem _root_.solution {a b : Fin d → MvPowerSeries τ C} (ha : NC a) (hb : NC b) {f : PS C 2 d} (hf : constantCoeff f = 0) :
    constantCoeff (ev2 a b f) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (nc2 ha hb)) (nc2 ha hb) hf
end GlobalTheory.ColApprox

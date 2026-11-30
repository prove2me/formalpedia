-- Prove2me | solution 1 for P2M_GlobalTheory_GaugeCoef_intS_X__3d36db704e83
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:44:06.69976+00:00
-- url     : https://prove2.me/submissions/eee6112d-aacd-4927-8452-4431e6e5898e

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLog
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0f.hex_52.Thm_GlobalTheory_RowVal_intS_X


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
open GlobalTheory GlobalTheory.GaugeCoef
open scoped BigOperators
open Classical MvPowerSeries Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLaw.AddCurve GlobalTheory.CurveJet GlobalTheory.PlaceProj
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace GlobalTheory.GaugeCoef
theorem _root_.solution {V : VF C} {σ : Type} (s : σ) : IntS V (MvPowerSeries.X s : MvPowerSeries σ C) :=
  GlobalTheory.RowVal.intS_X s
end GlobalTheory.GaugeCoef

-- Prove2me | Theorems.hex_17.hex_6d.Thm_GlobalTheory_GaugeCoef_hCoef_of_lg
-- name    : GlobalTheory.GaugeCoef.hCoef_of_lg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:41:31.969336+00:00
-- url     : https://prove2.me/theorems/176d3d4c-fae9-5247-a96e-26bb48334668
-- title:
--   Gauge Coef: h Coef of lg
-- statement:
--   The Gauge Coef construction uses the h Coef of lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralSmulCurveCoeffSeriesOfChartHOfLinearLog.lean#L353-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralSmulCurveCoeffSeriesOfChartHOfLinearLog.lean#L353-L378

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLog
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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

theorem GlobalTheory.GaugeCoef.hCoef_of_lg {X : RawChart C d I κ} {V : VF C} (h : RLaw X V) {N : ℕ} {γ δ : κ → PowerSeries C} {s : C}
    (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0) (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hl : ∀ i n, 2 ≤ n → n < N → PowerSeries.coeff n (alongCv γ (X.lg i)) = 0)
    (hs : ∀ i, alongCv δ (X.lg i) = s • alongCv γ (X.lg i)) {n : ℕ} (hn : n < N) :
    hCoef X δ n = s ^ n • hCoef X γ n := by sorry

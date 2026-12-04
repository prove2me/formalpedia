-- Prove2me | Theorems.hex_3e.hex_ca.Thm_GlobalTheory_AnReadModel_not_holo_conj
-- name    : GlobalTheory.AnReadModel.not_holo_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:03:49.773481+00:00
-- url     : https://prove2.me/theorems/3eca0b75-de53-5739-9707-433925613f15
-- title:
--   An Read Model: not holo conj
-- statement:
--   The An Read Model construction uses the not holo conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/VolumeBallOne.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/VolumeBallOne.lean#L118-L128

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_24.hex_96.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_InhHasFDerivAtNormSq
import Definitions.hex_c3.hex_f1.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_LeviVA
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolumeBallOne
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.AnReadModel
open GlobalTheory.CxPts GlobalTheory.AnRead
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}

theorem GlobalTheory.AnReadModel.not_holo_conj (R : AnRead (CanonLB.affStr k D) σ D) (a : Fin D) :
    ¬ R.HoloOn univ fun z => starRingEnd ℂ (X a z) := by sorry

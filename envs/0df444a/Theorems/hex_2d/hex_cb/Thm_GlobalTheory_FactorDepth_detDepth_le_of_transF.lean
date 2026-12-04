-- Prove2me | Theorems.hex_2d.hex_cb.Thm_GlobalTheory_FactorDepth_detDepth_le_of_transF
-- name    : GlobalTheory.FactorDepth.detDepth_le_of_transF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:51:08.70103+00:00
-- url     : https://prove2.me/theorems/2dcb3ee1-2756-5f57-92f9-b0f1ae9f55e9
-- title:
--   Factor Depth: det Depth le of trans F
-- statement:
--   The Factor Depth construction uses the det Depth le of trans F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFactorDepthInChartChartIndependent.lean#L120-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFactorDepthInChartChartIndependent.lean#L120-L160

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NuAlgLeOfCharts
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_42.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermLinearPartCoordinatePointZero
import Definitions.hex_51.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TangentEqLcZero
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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
open GlobalTheory GlobalTheory.FactorDepth
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.GermDerivativeLinearMaps GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.LawLog
variable {C : Type} [Field C] [CharZero C] {d : ℕ}
open ReciprocityTheory.PGsh GlobalTheory.FGDepth

theorem GlobalTheory.FactorDepth.detDepth_le_of_transF {R : Type} [CommRing R] (v : AddValuation C (WithTop ℝ)) (j : R →+* C)
    (hj : ∀ r, IsIntV v (j r)) (F F' : Fin d → PS R 2 d) (hF : ∀ a, constantCoeff (F a) = 0)
    (φ φi : Pt R 1 d) (hi : IsInvPair φ φi)
    (ht : ∀ a, F' a = transF F φ φi a) (L L' : FGLaw C d) (hL : ∀ a, L.F a = MvPowerSeries.map j (F a))
    (hL' : ∀ a, L'.F a = MvPowerSeries.map j (F' a))
    (hI : ∀ a, MvIsInt v (subst (twoVars C d) (L.F a))) (hI' : ∀ a, MvIsInt v (subst (twoVars C d) (L'.F a)))
    {i : ℕ} (u u' : Fin i → Fin d → R) (hu : ∀ a, u a = (dLin φ).mulVec (u' a)) (k : ℕ) :
    detDepth (logFGLOf v L' hI') (fun a e => j (u' a e)) k ≤ detDepth (logFGLOf v L hI) (fun a e => j (u a e)) k := by sorry

-- Prove2me | Theorems.hex_1a.hex_c6.Thm_GlobalTheory_CompanionTheory_Metric_UnitMinor_det_castLE_triangular
-- name    : GlobalTheory.CompanionTheory.Metric.UnitMinor.det_castLE_triangular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:36.518138+00:00
-- url     : https://prove2.me/theorems/1ac6f199-bc48-4a7b-b849-daf13777b3f8
-- title:
--   Unit Minor: det cast LE triangular
-- statement:
--   The Unit Minor construction uses the det cast LE triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorRatioRegularOfInverse.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorRatioRegularOfInverse.lean#L43-L54

import Mathlib
import Definitions.hex_bc.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFact
import Definitions.hex_98.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.UnitMinor

theorem GlobalTheory.CompanionTheory.Metric.UnitMinor.det_castLE_triangular {Φ : Type*} [CommRing Φ] {r a : ℕ} (ha : a ≤ r)
    (U : Matrix (Fin r) (Fin r) Φ) (hU : U.BlockTriangular id) :
    (U.submatrix (Fin.castLE ha) (Fin.castLE ha)).det =
      ∏ l : Fin a, U (Fin.castLE ha l) (Fin.castLE ha l) := by sorry

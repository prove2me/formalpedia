-- Prove2me | Theorems.hex_08.hex_93.Thm_GlobalTheory_PointFormSign_isUnit_det_domGram
-- name    : GlobalTheory.PointFormSign.isUnit_det_domGram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:04:34.489719+00:00
-- url     : https://prove2.me/theorems/0893cfbf-fe71-57fb-a924-b2f222c9eb98
-- title:
--   Point Form Sign: is Unit det dom Gram
-- statement:
--   The Point Form Sign construction uses the is Unit det dom Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNegHermitianSquareCurvatureOfHolomorphicFrameC.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNegHermitianSquareCurvatureOfHolomorphicFrameC.lean#L20-L23

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_6b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureOfHolomorphicFrameC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.PointFormSign

theorem GlobalTheory.PointFormSign.isUnit_det_domGram {m r : ℕ} (x : Fin m → Fin r → ℂ)
    (hx : IsUnit (1 - Matrix.of x * (Matrix.of x)ᴴ).det) : IsUnit (domGram m r x).det := by sorry

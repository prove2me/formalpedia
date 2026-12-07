-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_rpow_neg_le_d94f18399022
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:37.988951+00:00
-- url     : https://prove2.me/submissions/b06fd76c-ccf0-4099-9c3f-2ba31ce9babe

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
import Definitions.hex_e0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_ShiftedSumIntegralStatement
import Definitions.hex_02.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_CotangentSumStatement
import Definitions.hex_fb.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LogEtaStatement
import Definitions.hex_fa.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_GammaZetaLimitStatement
import Definitions.hex_06.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open Filter Topology Set
open scoped Real UpperHalfPlane ModularForm
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution {X s : ℝ} (hX : 0 < X) (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    X ^ (-s) ≤ X ^ (-1 : ℝ) + X ^ (-2 : ℝ) := by
  rcases le_total 1 X with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (show -s ≤ -1 by linarith)
    have := Real.rpow_nonneg hX.le (-2 : ℝ)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hX h (show (-2 : ℝ) ≤ -s by linarith)
    have := Real.rpow_nonneg hX.le (-1 : ℝ)
    linarith
end GroundTheory.Heights₂.Heights.ChowlaSelberg

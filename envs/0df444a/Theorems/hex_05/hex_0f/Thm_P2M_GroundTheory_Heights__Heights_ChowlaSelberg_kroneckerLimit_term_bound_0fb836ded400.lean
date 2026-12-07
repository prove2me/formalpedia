-- Prove2me | Theorems.hex_05.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_term_bound_0fb836ded400
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_term_bound_0fb836ded400
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:53.485707+00:00
-- url     : https://prove2.me/theorems/050ff0f7-7bd2-5ff9-b746-1e4bc7f2b5b9
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit term bound 0fb836ded400: P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit term bound 0fb836ded400
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit term bound 0fb836ded400 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit term bound 0fb836ded400 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerLimit.lean#L93-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerLimit.lean#L93-L113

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_term_bound_0fb836ded400 (hI : PowerIntegral.Statement) (hT : ShiftedSumIntegral.Statement)
    {y : ℝ} (hy : 0 < y) (x : ℝ) (m : ℕ) {s : ℝ} (h1 : 1 < s) (h2 : s < 2) :
    ‖y ^ s * ((∑' n : ℤ, (((n : ℝ) + (m + 1) * x) ^ 2 + ((m + 1) * y) ^ 2) ^ (-s)) -
        √π * Real.Gamma (s - 1 / 2) / Real.Gamma s * ((m + 1) * y) ^ (1 - 2 * s))‖ ≤
      (y ^ (-1 : ℝ) + y ^ (-2 : ℝ)) * ((m : ℝ) + 1) ^ (-2 : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«kroneckerLimit_term_bound» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_term_bound_0fb836ded400

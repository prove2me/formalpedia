-- Prove2me | Theorems.hex_0e.hex_50.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_zeta_two_cfea80f5163e
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_zeta_two_cfea80f5163e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:04.309223+00:00
-- url     : https://prove2.me/theorems/0e507f77-2969-5f84-b150-4e1836e1db23
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit tendsto zeta two cfea80f5163e: P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit tendsto zeta two cfea80f5163e
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit tendsto zeta two cfea80f5163e construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit tendsto zeta two cfea80f5163e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerLimit.lean#L44-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerLimit.lean#L44-L72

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_zeta_two_cfea80f5163e :
    Tendsto (fun s : ℝ ↦ ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * s))) (𝓝[>] 1) (𝓝 (π ^ 2 / 6)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«kroneckerLimit_tendsto_zeta_two» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_zeta_two_cfea80f5163e

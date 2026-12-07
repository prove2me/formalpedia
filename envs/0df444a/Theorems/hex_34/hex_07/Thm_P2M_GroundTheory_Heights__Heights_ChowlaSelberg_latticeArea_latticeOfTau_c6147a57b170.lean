-- Prove2me | Theorems.hex_34.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_latticeOfTau_c6147a57b170
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_latticeOfTau_c6147a57b170
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:14.325676+00:00
-- url     : https://prove2.me/theorems/340759d0-5aab-5b34-acde-0f4808ca348a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area lattice Of Tau c6147a57b170: P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area lattice Of Tau c6147a57b170
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area lattice Of Tau c6147a57b170 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area lattice Of Tau c6147a57b170 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhTau.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhTau.lean#L12-L21

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_22.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhTau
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
open GroundTheory.Global.Elliptic MeasureTheory ZSpan
open scoped Real ModularForm UpperHalfPlane
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_latticeOfTau_c6147a57b170 (τ : ℍ) : latticeArea (latticeOfTau τ).lattice = τ.im := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«latticeArea_latticeOfTau» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_latticeOfTau_c6147a57b170

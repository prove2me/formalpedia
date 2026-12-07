-- Prove2me | Theorems.hex_34.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_isTotallyComplex_230b626d22e3
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_isTotallyComplex_230b626d22e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:58.605457+00:00
-- url     : https://prove2.me/theorems/34b7958f-45a5-5042-bb83-96a75fa7f1a3
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean is Totally Complex 230b626d22e3: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean is Totally Complex 230b626d22e3
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean is Totally Complex 230b626d22e3 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean is Totally Complex 230b626d22e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L114-L115

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_isTotallyComplex_230b626d22e3 (S : PrimeDiscriminant K) : IsTotallyComplex K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«isTotallyComplex» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_isTotallyComplex_230b626d22e3

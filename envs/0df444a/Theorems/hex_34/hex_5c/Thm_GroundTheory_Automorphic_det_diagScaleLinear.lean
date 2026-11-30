-- Prove2me | Theorems.hex_34.hex_5c.Thm_GroundTheory_Automorphic_det_diagScaleLinear
-- name    : GroundTheory.Automorphic.det_diagScaleLinear
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:35.5035+00:00
-- url     : https://prove2.me/theorems/345c7864-4f17-5024-ae6f-861a6adefc92
-- title:
--   Automorphic: det diag Scale Linear
-- statement:
--   The Automorphic construction uses the det diag Scale Linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaUnipotentHaar.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaUnipotentHaar.lean#L132-L136

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]

theorem GroundTheory.Automorphic.det_diagScaleLinear (a : PosDiag n) :
    LinearMap.det (diagScaleLinear (𝕜 := 𝕜) a) = (iwasawaDelta (diagPosOf a : GL n 𝕜) : ℝ) := by sorry

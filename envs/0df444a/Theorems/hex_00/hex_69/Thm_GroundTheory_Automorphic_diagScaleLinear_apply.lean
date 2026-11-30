-- Prove2me | Theorems.hex_00.hex_69.Thm_GroundTheory_Automorphic_diagScaleLinear_apply
-- name    : GroundTheory.Automorphic.diagScaleLinear_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:35.069821+00:00
-- url     : https://prove2.me/theorems/00691dae-1660-52be-8868-33e4d21c9e5e
-- title:
--   Automorphic: diag Scale Linear apply
-- statement:
--   The Automorphic construction uses the diag Scale Linear apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaUnipotentHaar.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaUnipotentHaar.lean#L127-L130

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

theorem GroundTheory.Automorphic.diagScaleLinear_apply (a : PosDiag n) (v : StrictUpperIndex n → 𝕜) :
    diagScaleLinear a v = fun p => ((a.1 p.1.1 / a.1 p.1.2 : ℝ) : 𝕜) * v p := by sorry

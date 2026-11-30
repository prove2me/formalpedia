-- Prove2me | Theorems.hex_11.hex_f0.Thm_GroundTheory_Automorphic_GJGlobal_mellin_eq_add_of_convergent
-- name    : GroundTheory.Automorphic.GJGlobal.mellin_eq_add_of_convergent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:43:14.806945+00:00
-- url     : https://prove2.me/theorems/11f0bfec-864f-4271-a268-872509ffc45a
-- title:
--   GJGlobal: mellin eq add of convergent
-- statement:
--   The GJGlobal construction uses the mellin eq add of convergent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L55-L66

import Mathlib
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
variable {J J' : ℝ → ℂ}

theorem GroundTheory.Automorphic.GJGlobal.mellin_eq_add_of_convergent {w : ℂ} (hc : MellinConvergent J w) :
    mellin J w = mellin ((Ici (1 : ℝ)).indicator J) w + mellin ((Iio (1 : ℝ)).indicator J) w := by sorry

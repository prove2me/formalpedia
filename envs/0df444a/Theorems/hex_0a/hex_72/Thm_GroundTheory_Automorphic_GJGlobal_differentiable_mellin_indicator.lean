-- Prove2me | Theorems.hex_0a.hex_72.Thm_GroundTheory_Automorphic_GJGlobal_differentiable_mellin_indicator
-- name    : GroundTheory.Automorphic.GJGlobal.differentiable_mellin_indicator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:49.428587+00:00
-- url     : https://prove2.me/theorems/0a72ac89-2bc9-49fb-a890-c0c662dbef4a
-- title:
--   GJGlobal: differentiable mellin indicator
-- statement:
--   The GJGlobal construction uses the differentiable mellin indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L38-L43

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

theorem GroundTheory.Automorphic.GJGlobal.differentiable_mellin_indicator {A : Set ℝ} (hA : A ⊆ Ici 1) (hAt : A ∈ atTop)
    (hloc : LocallyIntegrableOn (A.indicator J) (Ioi 0))
    (hd : ∀ a : ℝ, J =O[atTop] (· ^ (-a))) : Differentiable ℂ (mellin (A.indicator J)) := by sorry

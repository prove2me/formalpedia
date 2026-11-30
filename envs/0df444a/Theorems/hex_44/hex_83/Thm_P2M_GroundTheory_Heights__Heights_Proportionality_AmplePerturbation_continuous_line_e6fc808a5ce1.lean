-- Prove2me | Theorems.hex_44.hex_83.Thm_P2M_GroundTheory_Heights__Heights_Proportionality_AmplePerturbation_continuous_line_e6fc808a5ce1
-- name    : P2M_GroundTheory_Heights__Heights_Proportionality_AmplePerturbation_continuous_line_e6fc808a5ce1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:54:28.89904+00:00
-- url     : https://prove2.me/theorems/4483fa44-e94d-444c-a6df-f5cb2bb69f6c
-- title:
--   P2 M Ground Theory Heights  Heights Proportionality Ample Perturbation continuous line e6fc808a5ce1: P2 M Ground Theory Heights  Heights Proportionality Ample Perturbation continuous line e6fc808a5ce1
-- statement:
--   The P2 M Ground Theory Heights  Heights Proportionality Ample Perturbation continuous line e6fc808a5ce1 construction uses the P2 M Ground Theory Heights  Heights Proportionality Ample Perturbation continuous line e6fc808a5ce1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Proportionality/PAmplePerturbation.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Proportionality/PAmplePerturbation.lean#L7-L27

import Mathlib
import Definitions.hex_3f.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_Proportionality_Statements
import Definitions.hex_40.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Proportionality_PAmplePerturbation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Proportionality

theorem P2M_GroundTheory_Heights__Heights_Proportionality_AmplePerturbation_continuous_line_e6fc808a5ce1 {V : Type} [AddCommGroup V] [Module ℝ V] {D : ℕ}
    (I : MultilinearMap ℝ (fun _ : Fin D => V) ℝ) (x y : Fin D → V) :
    Continuous fun ε : ℝ => I (fun i => x i + ε • y i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Proportionality».«AmplePerturbation».«continuous_line» := P2M_GroundTheory_Heights__Heights_Proportionality_AmplePerturbation_continuous_line_e6fc808a5ce1

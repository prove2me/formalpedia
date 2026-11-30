-- Prove2me | Theorems.hex_3c.hex_f3.Thm_GroundTheory_Automorphic_GL2Classical_norm_adelicLift
-- name    : GroundTheory.Automorphic.GL2Classical.norm_adelicLift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:29:19.741644+00:00
-- url     : https://prove2.me/theorems/3cf3b7cc-fadc-5dd7-ae47-7a338052092e
-- title:
--   GL2 Classical: norm adelic Lift
-- statement:
--   The GL2 Classical construction uses the norm adelic Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Growth.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Growth.lean#L25-L27

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.norm_adelicLift (f : ℍ → ℂ) (g : AdelicGL ℚ 2) :
    ∃ z : ℍ, ‖adelicLift N k f g‖ = Real.sqrt z.im ^ k * ‖f z‖ := by sorry

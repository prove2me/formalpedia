-- Prove2me | Theorems.hex_0e.hex_6e.Thm_GroundTheory_Automorphic_GL2Classical_realEquiv_algebraMap
-- name    : GroundTheory.Automorphic.GL2Classical.realEquiv_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:29:18.285434+00:00
-- url     : https://prove2.me/theorems/0e6e06be-3415-5fc1-b6bc-fd291d51685a
-- title:
--   GL2 Classical: real Equiv algebra Map
-- statement:
--   The GL2 Classical construction uses the real Equiv algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L53-L56

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GroundTheory.Automorphic.GL2Classical.realEquiv_algebraMap (q : ℚ) :
    RationalIdeles.realEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) q) = q := by sorry

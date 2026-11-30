-- Prove2me | Theorems.hex_16.hex_af.Thm_GroundTheory_Automorphic_GL2Classical_toReal_mapGL
-- name    : GroundTheory.Automorphic.GL2Classical.toReal_mapGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:13.597686+00:00
-- url     : https://prove2.me/theorems/16af26e6-f96d-5138-8ce4-c719be5f9136
-- title:
--   GL2 Classical: to Real map GL
-- statement:
--   The GL2 Classical construction uses the to Real map GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L113-L117

import Mathlib
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CongruenceSubgroup
open GroundTheory.Global
open scoped MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]

theorem GroundTheory.Automorphic.GL2Classical.toReal_mapGL (σ : SL(2, ℤ)) :
    toReal (Matrix.SpecialLinearGroup.mapGL ℚ σ) = Matrix.SpecialLinearGroup.mapGL ℝ σ := by sorry

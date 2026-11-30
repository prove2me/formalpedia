-- Prove2me | Theorems.hex_3f.hex_17.Thm_GroundTheory_Automorphic_GL2Classical_realEmb_realPart_mul_finEmb
-- name    : GroundTheory.Automorphic.GL2Classical.realEmb_realPart_mul_finEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:13.479415+00:00
-- url     : https://prove2.me/theorems/3f1727fc-f406-4edc-8311-5796bb0ec2c2
-- title:
--   GL2 Classical: real Emb real Part mul fin Emb
-- statement:
--   The GL2 Classical construction uses the real Emb real Part mul fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L65-L69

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

theorem GroundTheory.Automorphic.GL2Classical.realEmb_realPart_mul_finEmb (g : AdelicGL ℚ 2) :
    realEmb (realPart g) * finEmb ℚ 2 (prodEquiv ℚ 2 g).2 = g := by sorry

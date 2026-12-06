-- Prove2me | Theorems.hex_33.hex_88.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_weightSpan_0dc144a09062
-- name    : P2M_GroundTheory_Automorphic_GL2Classical__c_weightSpan_0dc144a09062
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:13:19.319481+00:00
-- url     : https://prove2.me/theorems/338876c8-d8de-513c-9b13-146fb3b83538
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical  c weight Span 0dc144a09062: P2 M Ground Theory Automorphic GL2 Classical  c weight Span 0dc144a09062
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical  c weight Span 0dc144a09062 construction uses the P2 M Ground Theory Automorphic GL2 Classical  c weight Span 0dc144a09062 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L353-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L353-L374

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)

theorem P2M_GroundTheory_Automorphic_GL2Classical__c_weightSpan_0dc144a09062 (x : archCompact ℚ 2) : ∀ v ∈ weightSpan f, σc x v ∈ weightSpan f := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«σc_weightSpan» := P2M_GroundTheory_Automorphic_GL2Classical__c_weightSpan_0dc144a09062

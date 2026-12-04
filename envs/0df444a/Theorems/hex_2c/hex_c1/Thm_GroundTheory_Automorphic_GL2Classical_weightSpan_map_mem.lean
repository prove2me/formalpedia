-- Prove2me | Theorems.hex_2c.hex_c1.Thm_GroundTheory_Automorphic_GL2Classical_weightSpan_map_mem
-- name    : GroundTheory.Automorphic.GL2Classical.weightSpan_map_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:15:11.406605+00:00
-- url     : https://prove2.me/theorems/2cc12110-7cd1-503e-9015-0b507b228d38
-- title:
--   GL2 Classical: weight Span map mem
-- statement:
--   The GL2 Classical construction uses the weight Span map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L283-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L283-L287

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

theorem GroundTheory.Automorphic.GL2Classical.weightSpan_map_mem (op : Module.End ℂ (cuspForms ℚ 2))
    (h : ∀ i, ∀ v ∈ weightPiece f i, op v ∈ weightSpan f) : ∀ v ∈ weightSpan f, op v ∈ weightSpan f := by sorry

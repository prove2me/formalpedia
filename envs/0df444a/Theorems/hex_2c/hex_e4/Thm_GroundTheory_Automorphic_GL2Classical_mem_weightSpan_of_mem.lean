-- Prove2me | Theorems.hex_2c.hex_e4.Thm_GroundTheory_Automorphic_GL2Classical_mem_weightSpan_of_mem
-- name    : GroundTheory.Automorphic.GL2Classical.mem_weightSpan_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:13:18.151482+00:00
-- url     : https://prove2.me/theorems/2ce4d3c4-35e1-5f3d-88fe-98ba3858ba69
-- title:
--   GL2 Classical: mem weight Span of mem
-- statement:
--   The GL2 Classical construction uses the mem weight Span of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L280-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L280-L281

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

theorem GroundTheory.Automorphic.GL2Classical.mem_weightSpan_of_mem {i : ℕ ⊕ ℕ} {v : cuspForms ℚ 2} (hv : v ∈ weightPiece f i) : v ∈ weightSpan f := by sorry

-- Prove2me | Theorems.hex_18.hex_65.Thm_GroundTheory_Automorphic_GL2Classical_sum_exp_mul_div
-- name    : GroundTheory.Automorphic.GL2Classical.sum_exp_mul_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:53:58.168252+00:00
-- url     : https://prove2.me/theorems/1865326d-034a-5624-a010-f48d329a56f3
-- title:
--   GL2 Classical: sum exp mul div
-- statement:
--   The GL2 Classical construction uses the sum exp mul div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L75-L92

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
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
open scoped MatrixGroups ModularForm Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (p : ℕ) [NeZero p]

theorem GroundTheory.Automorphic.GL2Classical.sum_exp_mul_div (m : ℕ) :
    ∑ j : Fin p, Complex.exp (2 * π * I * ((j : ℕ) * m : ℂ) / p) = if p ∣ m then (p : ℂ) else 0 := by sorry

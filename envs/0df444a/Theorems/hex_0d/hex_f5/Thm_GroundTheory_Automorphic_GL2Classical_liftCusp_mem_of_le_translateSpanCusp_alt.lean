-- Prove2me | Theorems.hex_0d.hex_f5.Thm_GroundTheory_Automorphic_GL2Classical_liftCusp_mem_of_le_translateSpanCusp_alt
-- name    : GroundTheory.Automorphic.GL2Classical.liftCusp_mem_of_le_translateSpanCusp_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:51:00.858655+00:00
-- url     : https://prove2.me/theorems/0df51446-85e7-549f-ba7d-4ccffe5dbfa5
-- title:
--   GL2 Classical: lift Cusp mem of le translate Span Cusp alt
-- statement:
--   The GL2 Classical construction uses the lift Cusp mem of le translate Span Cusp alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L137-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L137-L201

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GL2Classical.liftCusp_mem_of_le_translateSpanCusp_alt (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (ev : ℕ → ℂ) (hf : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k f = ev p • f)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) (Y : Submodule ℂ (cuspForms ℚ 2)) (hYT : Y ≤ translateSpanCusp f)
    (hY : ∀ g, ∀ y ∈ Y, finRepCusp ℚ 2 g y ∈ Y) (hY0 : Y ≠ ⊥) : liftCusp f ∈ Y := by sorry

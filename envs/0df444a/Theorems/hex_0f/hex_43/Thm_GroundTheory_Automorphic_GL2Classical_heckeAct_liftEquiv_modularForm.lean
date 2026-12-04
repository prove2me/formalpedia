-- Prove2me | Theorems.hex_0f.hex_43.Thm_GroundTheory_Automorphic_GL2Classical_heckeAct_liftEquiv_modularForm
-- name    : GroundTheory.Automorphic.GL2Classical.heckeAct_liftEquiv_modularForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:49:37.80862+00:00
-- url     : https://prove2.me/theorems/0f43034a-7079-581f-8ce5-be7d1e66692d
-- title:
--   GL2 Classical: hecke Act lift Equiv modular Form
-- statement:
--   The GL2 Classical construction uses the hecke Act lift Equiv modular Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeOperator.lean#L517-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeOperator.lean#L517-L524

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_1b.hex_8d.Def_GroundTheory_AutomorphicForms_HeckeAlgebraLevel
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped Pointwise MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {k : ℤ}
variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]
variable [Fact p.Prime]
open scoped Manifold
variable (k)
variable {k}

theorem GroundTheory.Automorphic.GL2Classical.heckeAct_liftEquiv_modularForm [MeasurableSpace (FiniteAdelicGL ℚ 2)]
    [BorelSpace (FiniteAdelicGL ℚ 2)] (μ : Measure (FiniteAdelicGL ℚ 2)) [μ.IsHaarMeasure]
    (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    heckeAct μ finRightRep ((heckeSet N p).indicator fun _ => (1 : ℂ))
        (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) =
      (((μ.real (Gamma0Level N : Set (FiniteAdelicGL ℚ 2)) : ℝ) : ℂ) * heckeConst p k) •
        (liftEquiv N k (heckeModular N p k f).toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) := by sorry

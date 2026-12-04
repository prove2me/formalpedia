-- Prove2me | Theorems.hex_0a.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeCusp
-- name    : GroundTheory.Automorphic.GL2Classical.coe_heckeCusp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:08:21.777234+00:00
-- url     : https://prove2.me/theorems/0a574732-315a-5ee3-ab80-192c3c4bd3c6
-- title:
--   GL2 Classical: coe hecke Cusp
-- statement:
--   The GL2 Classical construction uses the coe hecke Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeOperator.lean#L508-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeOperator.lean#L508-L509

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

theorem GroundTheory.Automorphic.GL2Classical.coe_heckeCusp (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    (heckeCusp N p k f : ℍ → ℂ) = heckeOp N p k f := by sorry

attribute [defeq] GroundTheory.Automorphic.GL2Classical.coe_heckeCusp

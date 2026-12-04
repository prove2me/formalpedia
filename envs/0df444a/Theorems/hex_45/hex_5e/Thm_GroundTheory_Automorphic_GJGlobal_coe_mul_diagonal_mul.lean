-- Prove2me | Theorems.hex_45.hex_5e.Thm_GroundTheory_Automorphic_GJGlobal_coe_mul_diagonal_mul
-- name    : GroundTheory.Automorphic.GJGlobal.coe_mul_diagonal_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:02:44.44759+00:00
-- url     : https://prove2.me/theorems/455e1ed5-821c-5d16-9a5f-c4f43832e6fb
-- title:
--   GJGlobal: coe mul diagonal mul
-- statement:
--   The GJGlobal construction uses the coe mul diagonal mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalTheta.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalTheta.lean#L104-L110

import Mathlib
import Definitions.hex_8a.hex_e5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalSingular
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
import Definitions.hex_30.hex_28.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeSummable
import Definitions.hex_97.hex_f7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.GJGlobal.coe_mul_diagonal_mul (t : {r : ℝ // 0 < r}) (a b : AdelicGLn.AdelicGL K n)
    (γ : GL (Fin n) K) :
    ((centralSection K n t * a * AdelicGLn.diagonal K n γ * b : AdelicGLn.AdelicGL K n) :
      Matrix (Fin n) (Fin n) 𝔸[K]) =
      ((centralSection K n t * a : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
        ratMat (γ : Matrix (Fin n) (Fin n) K) * (b : Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry

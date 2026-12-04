-- Prove2me | Theorems.hex_25.hex_b2.Thm_GroundTheory_Automorphic_GJGlobal_continuous_centralSection_mul_coe
-- name    : GroundTheory.Automorphic.GJGlobal.continuous_centralSection_mul_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:26:55.33755+00:00
-- url     : https://prove2.me/theorems/25b2e8d4-26a1-588b-9d28-8c6ec1125d10
-- title:
--   GJGlobal: continuous central Section mul coe
-- statement:
--   The GJGlobal construction uses the continuous central Section mul coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeCont.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeCont.lean#L95-L103

import Mathlib
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.continuous_centralSection_mul_coe : Continuous fun p : {r : ℝ // 0 < r} ×
    AdelicGLn.AdelicGL K n × AdelicGLn.AdelicGL K n =>
      ((Reduction.centralSection K n p.1 * p.2.1 : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry

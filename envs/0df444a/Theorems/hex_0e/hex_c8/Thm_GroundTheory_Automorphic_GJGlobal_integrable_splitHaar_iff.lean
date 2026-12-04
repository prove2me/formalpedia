-- Prove2me | Theorems.hex_0e.hex_c8.Thm_GroundTheory_Automorphic_GJGlobal_integrable_splitHaar_iff
-- name    : GroundTheory.Automorphic.GJGlobal.integrable_splitHaar_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:17:47.402189+00:00
-- url     : https://prove2.me/theorems/0ec8e36e-4d2f-5eae-b8c1-f81d2c4125be
-- title:
--   GJGlobal: integrable split Haar iff
-- statement:
--   The GJGlobal construction uses the integrable split Haar iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalHaar.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalHaar.lean#L47-L51

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (hn : 0 < n) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJGlobal.integrable_splitHaar_iff {E : Type*} [NormedAddCommGroup E] (H : AdelicGLn.AdelicGL K n → E) :
    Integrable H (splitHaar hn μ) ↔
      Integrable (fun p : normOneGL K n × {r : ℝ // 0 < r} =>
        H ((p.1 : AdelicGLn.AdelicGL K n) * centralSection K n p.2)) (μ.prod posRealMeasure) := by sorry

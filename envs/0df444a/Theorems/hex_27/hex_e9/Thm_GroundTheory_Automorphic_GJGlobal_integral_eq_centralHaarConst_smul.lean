-- Prove2me | Theorems.hex_27.hex_e9.Thm_GroundTheory_Automorphic_GJGlobal_integral_eq_centralHaarConst_smul
-- name    : GroundTheory.Automorphic.GJGlobal.integral_eq_centralHaarConst_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:44.670771+00:00
-- url     : https://prove2.me/theorems/27e9d192-6df3-549b-be1d-5aa180a1c89e
-- title:
--   GJGlobal: integral eq central Haar Const smul
-- statement:
--   The GJGlobal construction uses the integral eq central Haar Const smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalHaar.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalHaar.lean#L64-L81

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
variable (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJGlobal.integral_eq_centralHaarConst_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : AdelicGLn.AdelicGL K n → E} (hH : Integrable H ν) :
    ∫ g, H g ∂ν = (centralHaarConst hn μ ν : ℝ) •
      ∫ s, ∫ y, H (centralSection K n s * (y : AdelicGLn.AdelicGL K n)) ∂μ ∂posRealMeasure := by sorry

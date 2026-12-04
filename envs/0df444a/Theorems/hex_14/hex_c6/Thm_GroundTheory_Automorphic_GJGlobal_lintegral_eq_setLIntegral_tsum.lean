-- Prove2me | Theorems.hex_14.hex_c6.Thm_GroundTheory_Automorphic_GJGlobal_lintegral_eq_setLIntegral_tsum
-- name    : GroundTheory.Automorphic.GJGlobal.lintegral_eq_setLIntegral_tsum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:57.666352+00:00
-- url     : https://prove2.me/theorems/14c61a2c-8f45-52f2-924a-aea52732f376
-- title:
--   GJGlobal: lintegral eq set LIntegral tsum
-- statement:
--   The GJGlobal construction uses the lintegral eq set LIntegral tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L43-L51

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set ComplexConjugate
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJGlobal.lintegral_eq_setLIntegral_tsum {h : normOneGL K n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂μ = ∫⁻ y in fundamentalDomain (rationalGLOne K n),
      ∑' γ : GL (Fin n) K, h (ratElt γ * y) ∂μ := by sorry

-- Prove2me | Theorems.hex_44.hex_27.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_term_92ece38b2603
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_term_92ece38b2603
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:31.351538+00:00
-- url     : https://prove2.me/theorems/44274e44-7bc4-5ca1-a8a6-e93d571a5a11
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integrable term 92ece38b2603: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integrable term 92
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integrable term 92ece38b2603 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integrable term 92ece38b2603 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L50-L58

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_term_92ece38b2603 (h0 : ZonalBilinearFormula.Statement) (a b : ℕ) :
    Integrable (fun p : Sphere2 × Sphere2 =>
      kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * (height p.1 ^ a * height p.2 ^ b)) pairMeasure := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«integrable_term» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_term_92ece38b2603

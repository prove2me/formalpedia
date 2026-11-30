-- Prove2me | Theorems.hex_02.hex_18.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_add_re_add_const_0a5634d4ff25
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_add_re_add_const_0a5634d4ff25
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:47:35.794132+00:00
-- url     : https://prove2.me/theorems/0218738c-42ce-412d-ad07-493936b795f4
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements is Psh add re add const 0a5634d4ff25: P2 M Ground Theory Heights  Heights Nine Statements is Psh add re add const 0a5634d4ff25
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements is Psh add re add const 0a5634d4ff25 construction uses the P2 M Ground Theory Heights  Heights Nine Statements is Psh add re add const 0a5634d4ff25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L116-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L116-L151

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_add_re_add_const_0a5634d4ff25 {U : Set (Fin d → ℂ)} (hU : IsOpen U) {φ : (Fin d → ℂ) → ℝ} (hφ : IsPsh U φ)
    {G : (Fin d → ℂ) → ℂ} (hG : DifferentiableOn ℂ G U) (c : ℝ) :
    IsPsh U (fun w => φ w + (G w).re + c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«isPsh_add_re_add_const» := P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_add_re_add_const_0a5634d4ff25

-- Prove2me | Theorems.hex_04.hex_95.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_shTot_relation_trivial_718e0f1a34fa
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_shTot_relation_trivial_718e0f1a34fa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:54:29.837345+00:00
-- url     : https://prove2.me/theorems/0495561a-6fa1-4f03-bf97-10589146abdf
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B sh Tot relation trivial 718e0f1a34fa: P2 M Ground Theory Heights  Heights Theorem B sh Tot relation trivial 718e0f1a34fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B sh Tot relation trivial 718e0f1a34fa construction uses the P2 M Ground Theory Heights  Heights Theorem B sh Tot relation trivial 718e0f1a34fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShTotIndependent.lean#L38-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShTotIndependent.lean#L38-L71

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)

theorem P2M_GroundTheory_Heights__Heights_TheoremB_shTot_relation_trivial_718e0f1a34fa (hSh : ShOfPower.Statement) (hTot : TotOfPower.Statement)
    (hEval : DegPolyEval.Statement) (hC : CFlPos.Statement) (a b : Fin d.f → ℚ)
    (hab : ∑ τ, a τ • shOn d τ + ∑ τ, b τ • totOn d τ = 0) : a = 0 ∧ b = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«shTot_relation_trivial» := P2M_GroundTheory_Heights__Heights_TheoremB_shTot_relation_trivial_718e0f1a34fa

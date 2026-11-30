-- Prove2me | Theorems.hex_41.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_tsum_bound_8d77293718a5
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_tsum_bound_8d77293718a5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:15.608744+00:00
-- url     : https://prove2.me/theorems/41f1343e-c30a-45a7-ae61-aecfd41d60f5
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B rest Series tsum bound 8d77293718a5: P2 M Ground Theory Heights  Heights Theorem B rest Series tsum bound 8d77293718a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B rest Series tsum bound 8d77293718a5 construction uses the P2 M Ground Theory Heights  Heights Theorem B rest Series tsum bound 8d77293718a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestPBound.lean#L42-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestPBound.lean#L42-L81

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e7.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestPBound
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
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_tsum_bound_8d77293718a5 (d : IndexData) (p : ℕ) (hp : p.Prime) (φ : Equiv.Perm (Emb d))
    (Q : ℕ → Fin d.f → XPoly d) (τ : Fin d.f) (k : ℕ) (hk : 2 ≤ k) :
    Summable (restSeries d p φ Q τ k) ∧
      |∑' n : ℕ, restSeries d p φ Q τ k n| ≤ restCoeffBound d Q τ k * (2 * ((p : ℝ) ^ 2)⁻¹) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«restSeries_tsum_bound» := P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_tsum_bound_8d77293718a5

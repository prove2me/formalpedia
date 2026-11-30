-- Prove2me | Theorems.hex_46.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_restCoeffBound_nonneg_98b6c1076d4c
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_restCoeffBound_nonneg_98b6c1076d4c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:53:27.93389+00:00
-- url     : https://prove2.me/theorems/463beb47-3d29-4d45-b808-5bff4c7f24a0
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B rest Coeff Bound nonneg 98b6c1076d4c: P2 M Ground Theory Heights  Heights Theorem B rest Coeff Bound nonneg 98b6c1076d4c
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B rest Coeff Bound nonneg 98b6c1076d4c construction uses the P2 M Ground Theory Heights  Heights Theorem B rest Coeff Bound nonneg 98b6c1076d4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestPBound.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestPBound.lean#L14-L16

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_restCoeffBound_nonneg_98b6c1076d4c (d : IndexData) (Q : ℕ → Fin d.f → XPoly d) (τ : Fin d.f) (k : ℕ) :
    0 ≤ restCoeffBound d Q τ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«restCoeffBound_nonneg» := P2M_GroundTheory_Heights__Heights_TheoremB_restCoeffBound_nonneg_98b6c1076d4c

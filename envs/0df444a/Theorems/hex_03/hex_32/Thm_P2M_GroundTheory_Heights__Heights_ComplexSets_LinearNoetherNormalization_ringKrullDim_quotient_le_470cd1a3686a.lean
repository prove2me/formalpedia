-- Prove2me | Theorems.hex_03.hex_32.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_ringKrullDim_quotient_le_470cd1a3686a
-- name    : P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_ringKrullDim_quotient_le_470cd1a3686a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:30.4405+00:00
-- url     : https://prove2.me/theorems/03328618-3915-537e-b65e-c6fdc8b0b81b
-- title:
--   P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization ring Krull Dim quotient le 470cd1a3686a: P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization rin
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization ring Krull Dim quotient le 470cd1a3686a construction uses the P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization ring Krull Dim quotient le 470cd1a3686a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLinearNoetherNormalization.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLinearNoetherNormalization.lean#L11-L23

import Mathlib
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_ringKrullDim_quotient_le_470cd1a3686a {R : Type*} [CommRing R] (J : Ideal R)
    (k : WithBot ℕ∞) (h : ∀ W ∈ J.minimalPrimes, ringKrullDim (R ⧸ W) ≤ k) :
    ringKrullDim (R ⧸ J) ≤ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexSets».«LinearNoetherNormalization».«ringKrullDim_quotient_le» := P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_ringKrullDim_quotient_le_470cd1a3686a

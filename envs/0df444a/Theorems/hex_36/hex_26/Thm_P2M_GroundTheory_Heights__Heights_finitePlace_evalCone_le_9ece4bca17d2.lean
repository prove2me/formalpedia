-- Prove2me | Theorems.hex_36.hex_26.Thm_P2M_GroundTheory_Heights__Heights_finitePlace_evalCone_le_9ece4bca17d2
-- name    : P2M_GroundTheory_Heights__Heights_finitePlace_evalCone_le_9ece4bca17d2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:10.346994+00:00
-- url     : https://prove2.me/theorems/362631b1-c6c2-4392-8589-f466cd382879
-- title:
--   P2 M Ground Theory Heights  Heights finite Place eval Cone le 9ece4bca17d2: P2 M Ground Theory Heights  Heights finite Place eval Cone le 9ece4bca17d2
-- statement:
--   The P2 M Ground Theory Heights  Heights finite Place eval Cone le 9ece4bca17d2 construction uses the P2 M Ground Theory Heights  Heights finite Place eval Cone le 9ece4bca17d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L54-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L54-L75

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K : Type*} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_finitePlace_evalCone_le_9ece4bca17d2 (v : FinitePlace K) (y : Cone n K) {f : MvPolynomial (Coord n) ℤ}
    {δ : ι → ℕ} (hf : IsWeightedHomogeneous (coordDeg n) f δ) :
    v (evalCone y f) ≤ ∏ k, (⨆ i, v (y k i)) ^ δ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«finitePlace_evalCone_le» := P2M_GroundTheory_Heights__Heights_finitePlace_evalCone_le_9ece4bca17d2

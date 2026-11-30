-- Prove2me | Theorems.hex_25.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_finsum_log_finitePlace_natCast_57ee4ad9864c
-- name    : P2M_GroundTheory_Heights__Heights_finsum_log_finitePlace_natCast_57ee4ad9864c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:31.187452+00:00
-- url     : https://prove2.me/theorems/259c8fb4-d2f8-4d3f-96b4-a6abf8a37020
-- title:
--   P2 M Ground Theory Heights  Heights finsum log finite Place nat Cast 57ee4ad9864c: P2 M Ground Theory Heights  Heights finsum log finite Place nat Cast 57ee4ad9864c
-- statement:
--   The P2 M Ground Theory Heights  Heights finsum log finite Place nat Cast 57ee4ad9864c construction uses the P2 M Ground Theory Heights  Heights finsum log finite Place nat Cast 57ee4ad9864c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseHeight.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseHeight.lean#L20-L38

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_23.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseHeight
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

theorem P2M_GroundTheory_Heights__Heights_finsum_log_finitePlace_natCast_57ee4ad9864c {K : Type*} [Field K] [NumberField K] {δ : ℕ} (hδ : 0 < δ) :
    ∑ᶠ v : FinitePlace K, Real.log (v (δ : K)) = -(Module.finrank ℚ K * Real.log δ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«finsum_log_finitePlace_natCast» := P2M_GroundTheory_Heights__Heights_finsum_log_finitePlace_natCast_57ee4ad9864c

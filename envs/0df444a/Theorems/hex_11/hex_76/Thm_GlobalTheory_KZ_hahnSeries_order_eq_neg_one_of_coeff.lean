-- Prove2me | Theorems.hex_11.hex_76.Thm_GlobalTheory_KZ_hahnSeries_order_eq_neg_one_of_coeff
-- name    : GlobalTheory.KZ.hahnSeries_order_eq_neg_one_of_coeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:38.97089+00:00
-- url     : https://prove2.me/theorems/1176b45a-cddc-494e-9d23-657ded7236c5
-- title:
--   KZ: hahn Series order eq neg one of coeff
-- statement:
--   The KZ construction uses the hahn Series order eq neg one of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerJInvariantTranscendental.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerJInvariantTranscendental.lean#L8-L13

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerJInvariantTranscendental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.hahnSeries_order_eq_neg_one_of_coeff {Ω : Type} [Field Ω] {h : HahnSeries ℚ Ω}
    (h1 : h.coeff (-1) = 1) (h0 : ∀ r : ℚ, r < -1 → h.coeff r = 0) : h.order = -1 := by sorry

-- Prove2me | Theorems.hex_34.hex_f3.Thm_GlobalTheory_StripGrp_mul_eq_zero_of_blk
-- name    : GlobalTheory.StripGrp.mul_eq_zero_of_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:18.282204+00:00
-- url     : https://prove2.me/theorems/34f39b6c-c948-42ad-8b66-296d7b81075d
-- title:
--   Strip Grp: mul eq zero of blk
-- statement:
--   The Strip Grp construction uses the mul eq zero of blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactSubgroupSmoothCharacterDatumMonotone.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactSubgroupSmoothCharacterDatumMonotone.lean#L43-L51

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_3d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactModStabilizer
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSubgroupSmoothCharacterDatumMonotone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
noncomputable section
open GlobalTheory GlobalTheory.StripGrp
variable {k : Type} [Field k] [ValuativeRel k]
variable {n : ℕ}

theorem GlobalTheory.StripGrp.mul_eq_zero_of_blk {r : ℕ} {A B : Matrix (Fin n) (Fin n) k}
    (hA : ∀ i j : Fin n, ¬ ((i : ℕ) < r ∧ r ≤ (j : ℕ)) → A i j = 0)
    (hB : ∀ i j : Fin n, ¬ ((i : ℕ) < r ∧ r ≤ (j : ℕ)) → B i j = 0) : A * B = 0 := by sorry

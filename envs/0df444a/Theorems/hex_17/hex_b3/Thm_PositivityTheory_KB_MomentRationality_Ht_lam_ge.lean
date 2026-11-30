-- Prove2me | Theorems.hex_17.hex_b3.Thm_PositivityTheory_KB_MomentRationality_Ht_lam_ge
-- name    : PositivityTheory.KB.MomentRationality.Ht.lam_ge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:18:51.370217+00:00
-- url     : https://prove2.me/theorems/17b3101d-2bbb-586f-bb26-815d19ee448e
-- title:
--   Ht: lam ge
-- statement:
--   The Ht construction uses the lam ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/OfSInvCoe.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/OfSInvCoe.lean#L60-L66

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff
import Definitions.hex_d7.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_OneLeAbsNorm
import Definitions.hex_03.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_OfSInvCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.MomentRationality.Ht.lam_ge (hN : 1 ≤ N) {h : HS L N} {κ : ℝ} (hκ : ∀ y : Lat L N, y ≠ 0 → κ ≤ q h y) : κ ≤ lam h := by sorry

-- Prove2me | Theorems.hex_3d.hex_e1.Thm_GlobalTheory_Twist_ClassSumReindex_tsum_ratClass_eq_tsum_weighted
-- name    : GlobalTheory.Twist.ClassSumReindex.tsum_ratClass_eq_tsum_weighted
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:45:01.866611+00:00
-- url     : https://prove2.me/theorems/3de1c533-dea2-5702-9ab1-7067ef81c741
-- title:
--   Class Sum Reindex: tsum rat Class eq tsum weighted
-- statement:
--   The Class Sum Reindex construction uses the tsum rat Class eq tsum weighted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TsumSubgroupConjugacyClassEqTsumWeighted.lean#L8-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TsumSubgroupConjugacyClassEqTsumWeighted.lean#L8-L63

import Mathlib
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_18.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumSubgroupConjugacyClassEqTsumWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal
open GlobalTheory GlobalTheory.Twist GlobalTheory.Twist.ClassSumReindex

theorem GlobalTheory.Twist.ClassSumReindex.tsum_ratClass_eq_tsum_weighted (H : Type) [Group H] (Γ : Subgroup H) (γ : H) (_hγ : γ ∈ Γ)
    (α : H → ℝ≥0∞) (hα : ∀ y, ∑' h : Γ.subgroupOf (cent γ), α (((h : cent γ) : H) * y) = 1)
    (G : H → ℝ≥0∞) (x : H) :
    ∑' δ : GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.ratClass Γ γ, G (x⁻¹ * δ * x) =
      ∑' g : Γ, α ((g : H) * x) * G (((g : H) * x)⁻¹ * γ * ((g : H) * x)) := by sorry

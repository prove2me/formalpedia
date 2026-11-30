-- Prove2me | Theorems.hex_21.hex_11.Thm_GlobalTheory_MomCrit_evalFn_monomial
-- name    : GlobalTheory.MomCrit.evalFn_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:39.203855+00:00
-- url     : https://prove2.me/theorems/21112e27-26a2-4643-88e5-7103374d7414
-- title:
--   Mom Crit: eval Fn monomial
-- statement:
--   The Mom Crit construction uses the eval Fn monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L50-L54

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomCrit.evalFn_monomial (ι : ℂ ≃+* ℂ_[q]) {κ : Type} (u : κ →₀ ℕ) {k : ℕ} (j : Fin k → κ)
    (hu : Finsupp.toMultiset u = (↑(List.ofFn j) : Multiset κ)) (a : κ → ℤ_[q]) :
    evalFn ι (MvPolynomial.monomial u 1) a = ∏ l, zc (a (j l)) := by sorry

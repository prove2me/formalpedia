-- Prove2me | Theorems.hex_31.hex_ce.Thm_GlobalTheory_QLog_OpLin_coeff_subst_of_degree_le_one
-- name    : GlobalTheory.QLog.OpLin.coeff_subst_of_degree_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:25.848231+00:00
-- url     : https://prove2.me/theorems/31cec8a7-126a-5037-b3ab-6926c3da41f7
-- title:
--   Op Lin: coeff subst of degree le one
-- statement:
--   The Op Lin construction uses the coeff subst of degree le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L44-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L44-L74

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_3c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFormalGroupLawEvalPointsOfDegreeLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.OpLin
variable {R : Type} [CommRing R]

theorem GlobalTheory.QLog.OpLin.coeff_subst_of_degree_le_one {σ τ : Type} [Fintype σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ R} (hf : constantCoeff f = 0)
    {β : τ →₀ ℕ} (hβ : β.degree ≤ 1) :
    coeff β (subst a f) = ∑ s, coeff (Finsupp.single s 1) f * coeff β (a s) := by sorry

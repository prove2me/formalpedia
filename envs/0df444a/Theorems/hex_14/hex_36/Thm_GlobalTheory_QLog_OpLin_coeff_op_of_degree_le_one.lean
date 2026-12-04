-- Prove2me | Theorems.hex_14.hex_36.Thm_GlobalTheory_QLog_OpLin_coeff_op_of_degree_le_one
-- name    : GlobalTheory.QLog.OpLin.coeff_op_of_degree_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:47.425358+00:00
-- url     : https://prove2.me/theorems/143662bb-0420-5b3a-ac1e-444a1c72a0e2
-- title:
--   Op Lin: coeff op of degree le one
-- statement:
--   The Op Lin construction uses the coeff op of degree le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L101-L111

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
variable {B O : Type} [CommRing B] [CommRing O] {d : ℕ}

theorem GlobalTheory.QLog.OpLin.coeff_op_of_degree_le_one : ∀ {B O : Type} [CommRing B] [CommRing O] (θ : B →+* O) {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}, IsLift θ μ → ∀ {τ : Type}
    (u v : Fin d → MvPowerSeries τ B), (∀ j, constantCoeff (u j) = 0) →
    (∀ j, constantCoeff (v j) = 0) → ∀ (i : Fin d) (β : τ →₀ ℕ), β.degree ≤ 1 →
    coeff β (op μ u v i) = coeff β (u i + v i) := by sorry

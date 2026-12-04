-- Prove2me | Theorems.hex_10.hex_d7.Thm_GlobalTheory_Katz_SubstCalc_subst_powerSeriesEvalTwoGroups
-- name    : GlobalTheory.Katz.SubstCalc.subst_powerSeriesEvalTwoGroups
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:39:52.621152+00:00
-- url     : https://prove2.me/theorems/10d71f8c-1676-5df6-955c-7d00c829a42b
-- title:
--   Subst Calc: subst power Series Eval Two Groups
-- statement:
--   The Subst Calc construction uses the subst power Series Eval Two Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesEvalTwoGroupsRules.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesEvalTwoGroupsRules.lean#L29-L38

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRules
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
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.SubstCalc
variable {R : Type} [CommRing R]

theorem GlobalTheory.Katz.SubstCalc.subst_powerSeriesEvalTwoGroups {d : ℕ} {τ τ' : Type} [Finite τ] {u v : Fin d → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0)
    {a : τ → MvPowerSeries τ' R} (ha : ∀ t, constantCoeff (a t) = 0)
    (c : MvPowerSeries (Fin d ⊕ Fin d) R) :
    subst a (at2 c u v) = at2 c (fun i => subst a (u i)) (fun i => subst a (v i)) := by sorry

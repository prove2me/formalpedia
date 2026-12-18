-- Prove2me | Theorems.hex_36.hex_79.Thm_GlobalTheory_JSLog_cpow_neg_mul_nat
-- name    : GlobalTheory.JSLog.cpow_neg_mul_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:40:40.465978+00:00
-- url     : https://prove2.me/theorems/3679a20e-a1d6-5424-90ce-63e8dfa7bcbd
-- title:
--   JSLog: cpow neg mul nat
-- statement:
--   The JSLog construction uses the cpow neg mul nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L54-L55

import Mathlib
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_46.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex ComplexConjugate NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSLog

theorem GlobalTheory.JSLog.cpow_neg_mul_nat (q : ℕ) (s : ℂ) (n : ℕ) : (q : ℂ) ^ (-((n : ℂ) * s)) = ((q : ℂ) ^ (-s)) ^ n := by sorry

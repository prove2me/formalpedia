-- Prove2me | Theorems.hex_1d.hex_55.Thm_GlobalTheory_JSLog_hasSat_sat
-- name    : GlobalTheory.JSLog.hasSat_sat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:42:35.967538+00:00
-- url     : https://prove2.me/theorems/1d557375-3ba7-53c1-a88f-aed9af126e45
-- title:
--   JSLog: has Sat sat
-- statement:
--   The JSLog construction uses the has Sat sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L89-L94

import Mathlib
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_46.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormula
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat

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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.JSLog.hasSat_sat {a : ℕ} {π : CG E a} {T : Finset (HeightOneSpectrum (𝓞 E))} (h : UnrOutside T π)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ T) : π.HasSat w (sat π w) := by sorry

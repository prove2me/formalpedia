-- Prove2me | Theorems.hex_18.hex_35.Thm_GlobalTheory_CellDec_ChangeVar_secondCountable_GA_chv
-- name    : GlobalTheory.CellDec.ChangeVar.secondCountable_GA_chv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:26:30.033821+00:00
-- url     : https://prove2.me/theorems/1835444f-b654-5a5f-a945-48cb46addb07
-- title:
--   Change Var: second Countable GA chv
-- statement:
--   The Change Var construction uses the second Countable GA chv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUniformizerTorusTranslateUnipotentQuoti.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUniformizerTorusTranslateUnipotentQuoti.lean#L29-L35

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_1e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralQuotientComparisonFundamentalDomainsStatement
import Definitions.hex_7a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HaarMeasureInverseInvariantStatement
import Definitions.hex_67.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HaarMeasureUniformizerTranslateStatement
import Definitions.hex_31.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainRationalUpperUnitriangulaStatement
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_66.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUniformizerTorusTranslateUnipotentQuoti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CellDec
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
open GlobalTheory.CellDec.ChangeVar

theorem GlobalTheory.CellDec.ChangeVar.secondCountable_GA_chv : SecondCountableTopology (GA E n) := by sorry

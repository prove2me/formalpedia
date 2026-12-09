-- Prove2me | Theorems.hex_36.hex_9f.Thm_GlobalTheory_CellDec_ChangeVar_countable_NE
-- name    : GlobalTheory.CellDec.ChangeVar.countable_NE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:23:28.579386+00:00
-- url     : https://prove2.me/theorems/369f724f-aeed-526d-a02e-b5209f290063
-- title:
--   Change Var: countable NE
-- statement:
--   The Change Var construction uses the countable NE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUniformizerTorusTranslateUnipotentQuoti.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUniformizerTorusTranslateUnipotentQuoti.lean#L61-L66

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

theorem GlobalTheory.CellDec.ChangeVar.countable_NE : Countable (NE E n) := by sorry

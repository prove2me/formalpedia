-- Prove2me | Theorems.hex_2c.hex_1b.Thm_GlobalTheory_DecLocal_decEquiv
-- name    : GlobalTheory.DecLocal.decEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:44:18.466129+00:00
-- url     : https://prove2.me/theorems/2c1ba616-efc8-5308-afe2-09d2758c06ac
-- title:
--   Dec Local: dec Equiv
-- statement:
--   The Dec Local construction uses the dec Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupEquivLocalGaloisGroup.lean#L85-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupEquivLocalGaloisGroup.lean#L85-L100

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_2b.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_MemSpanLIff
import Definitions.hex_47.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_MemIntegralClosureIffMemBall
import Definitions.hex_cc.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_ExistsDen
import Definitions.hex_6e.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_IsEquivAdicAbvNormAbv
import Definitions.hex_aa.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_SpanLIsMaximal
import Definitions.hex_bb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionGroupEquivPadicGaloisStatement
import Definitions.hex_1f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalInertiaIffMemPlaceInertiaStatement
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupEquivLocalGaloisGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DecLocal
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial

theorem GlobalTheory.DecLocal.decEquiv : ReciprocityTheory.ChartRestriction.T2.DecEquiv := by sorry

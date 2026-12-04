-- Prove2me | Theorems.hex_08.hex_e6.Thm_P2M_GlobalTheory_WachPlace_wach_q__eq_bd9808347e8e
-- name    : P2M_GlobalTheory_WachPlace_wach_q__eq_bd9808347e8e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:45:13.470716+00:00
-- url     : https://prove2.me/theorems/08e6e6c4-f28b-5c5d-b035-e4985aac9315
-- title:
--   P2 M Global Theory Wach Place wach q  eq bd9808347e8e: P2 M Global Theory Wach Place wach q  eq bd9808347e8e
-- statement:
--   The P2 M Global Theory Wach Place wach q  eq bd9808347e8e construction uses the P2 M Global Theory Wach Place wach q  eq bd9808347e8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WachRingFactsUnramifiedLevelOne.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WachRingFactsUnramifiedLevelOne.lean#L51-L54

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapPadicIntFinExtInjective
import Definitions.hex_b4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiOntoOfUnramified
import Definitions.hex_db.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfAlgHomEqMul
import Definitions.hex_e2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardTorsionMulFinrank
import Definitions.hex_b0.hex_2f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeightDescentMinors
import Definitions.hex_1d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOne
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
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachPlace
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {K LL : FinExt l} {n : ℕ}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) n)

theorem P2M_GlobalTheory_WachPlace_wach_q__eq_bd9808347e8e : W.q₀ = q l ↥(OL LL) := by sorry

alias «GlobalTheory».«WachPlace».«wach_q₀_eq» := P2M_GlobalTheory_WachPlace_wach_q__eq_bd9808347e8e

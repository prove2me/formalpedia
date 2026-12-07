-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.tableDegreeThreeBase.twist_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:07:34.869232+00:00
-- url     : https://prove2.me/submissions/753a24c5-22f6-4749-bae6-fa4e0dc43a24

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariantStatement
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodicStatement
import Definitions.hex_73.hex_70.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TableDegreeThreeBase
import Theorems.hex_eb.hex_1a.Thm_GlobalTheory_CuspGeneric_dot_add_left
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.tableDegreeThreeBase
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]
namespace PositivityTheory.AdelicQuotientData.tableDegreeThreeBase
theorem _root_.solution {ψ : AddChar (Ad E) ℂ} (ξ η : ι → E) (x : ι → Ad E) :
    ψ (-dot ξ x) * ψ (dot η x) = ψ (dot (η - ξ) x) := by
  rw [sub_eq_add_neg, dot_add_left, dot_neg, AddChar.map_add_eq_mul, mul_comm]
end PositivityTheory.AdelicQuotientData.tableDegreeThreeBase

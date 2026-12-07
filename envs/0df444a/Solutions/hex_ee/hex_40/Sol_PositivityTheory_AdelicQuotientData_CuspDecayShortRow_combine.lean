-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CuspDecayShortRow.combine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:51:14.478363+00:00
-- url     : https://prove2.me/submissions/364296a2-8736-4b6e-8483-300345cb1dd8

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_11.hex_4c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CuspDecayShortRow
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
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.CuspDecayShortRow
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.AdelicQuotientData.CuspDecayShortRow
theorem _root_.solution {C B K P Q H v : ℝ} {N M : ℕ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hP : 0 < P) (hQ : 0 < Q)
    (hH : 0 ≤ H) (hPQ : P * Q ≤ K) (hlow : 1 ≤ B * P ^ N * H) (hv : v ≤ C * Q ^ (N * M)) :
    v ≤ C * (K ^ N * B) ^ M * H ^ M := by
  have hK : 0 ≤ K := le_trans (by positivity) hPQ
  have h1 : Q ^ N ≤ K ^ N * B * H := by
    calc Q ^ N ≤ Q ^ N * (B * P ^ N * H) := le_mul_of_one_le_right (by positivity) hlow
      _ = (P * Q) ^ N * B * H := by ring
      _ ≤ K ^ N * B * H := by gcongr
  calc v ≤ C * Q ^ (N * M) := hv
    _ = C * (Q ^ N) ^ M := by rw [pow_mul]
    _ ≤ C * (K ^ N * B * H) ^ M := by gcongr
    _ = C * (K ^ N * B) ^ M * H ^ M := by rw [mul_pow]; ring
end PositivityTheory.AdelicQuotientData.CuspDecayShortRow

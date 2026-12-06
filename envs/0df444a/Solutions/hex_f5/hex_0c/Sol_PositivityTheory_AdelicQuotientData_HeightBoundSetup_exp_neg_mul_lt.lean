-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.HeightBoundSetup.exp_neg_mul_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:47:04.675586+00:00
-- url     : https://prove2.me/submissions/2d20ddf5-041b-42df-9791-f85f95805133

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e8.hex_99.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightBoundSetup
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
open PositivityTheory.AdelicQuotientData.HeightBoundSetup
variable {G Γ : Type*} [MeasurableSpace G]
namespace PositivityTheory.AdelicQuotientData.HeightBoundSetup
theorem _root_.solution {c a x y : ℝ} : Real.exp (c * -a) * x < y ↔ x < Real.exp (c * a) * y := by
  rw [mul_neg, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]
end PositivityTheory.AdelicQuotientData.HeightBoundSetup

-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.blk_of_mir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:06:41.19143+00:00
-- url     : https://prove2.me/submissions/a10f7b81-750c-4730-9da4-55876fe88796

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_49.hex_9b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentMeasureProperties
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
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
open PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
variable {R : Type} [CommRing R] {k : ℕ}
variable {E : Type} [Field E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
theorem _root_.solution {j : ℕ} (hj : 1 ≤ j) {γ : GL (Fin k) E} (h : IsMir (j - 1) γ) : GlobalTheory j γ := by
  intro i c hic
  apply h
  rcases hic with hi | hc
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
end PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties

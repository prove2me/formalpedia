-- Prove2me | solution 2 for PositivityTheory.AdelicQuotientData.primeSetTwoBounds.blkU_val_of_not_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:58:22.688588+00:00
-- url     : https://prove2.me/submissions/bb337be6-f801-4ee6-bdfb-4a9a9396b3da

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
import Theorems.hex_0a.hex_f8.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_blkU_val_apply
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
open PositivityTheory.AdelicQuotientData.primeSetTwoBounds
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.primeSetTwoBounds
theorem _root_.solution {R : Type} [CommRing R] {r m : ℕ} (x : UnipotentBlockColumnIndex k r m → R) (i c : Fin k)
    (h : ¬ (i : ℕ) < c) : (blkU x : GL (Fin k) R).val i c = (1 : Matrix (Fin k) (Fin k) R) i c := by
  rw [blkU_val_apply, Finset.sum_eq_zero, add_zero]
  intro t _
  rw [if_neg]
  rintro ⟨e1, e2⟩
  have := t.2
  subst e1 e2
  omega
end PositivityTheory.AdelicQuotientData.primeSetTwoBounds

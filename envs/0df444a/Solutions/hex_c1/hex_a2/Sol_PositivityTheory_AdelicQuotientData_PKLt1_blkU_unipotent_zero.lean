-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKLt1.blkU_unipotent_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:07:01.258349+00:00
-- url     : https://prove2.me/submissions/2ff9ee80-dfe0-46e4-8973-8ce2387626a7

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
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
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}
omit [IsTotallyComplex E]
namespace PositivityTheory.AdelicQuotientData.PKLt1
theorem _root_.solution (x : UnipotentBlockColumnIndex m k k → Ad E) : UU 0 (blkU x : GA E m) := by
  have hp : ∀ i c : Fin m, (c : ℕ) ≤ i → posM (Subtype.val : UnipotentBlockColumnIndex m k k → Fin m × Fin m) x i c = 0 := by
    intro i c hci
    rw [posM, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Matrix.single_apply_of_ne]
    rintro ⟨e1, e2⟩
    have := t.2
    rw [e1, e2] at this
    omega
  refine ⟨fun i c hci => ?_, fun i => ?_, fun _ _ hc => absurd hc (Nat.not_lt_zero _)⟩
  · change (1 + posM _ x : Matrix (Fin m) (Fin m) (Ad E)) i c = 0
    rw [Matrix.add_apply, hp i c (le_of_lt hci), add_zero, Matrix.one_apply_ne (ne_of_gt hci)]
  · change (1 + posM _ x : Matrix (Fin m) (Fin m) (Ad E)) i i = 1
    rw [Matrix.add_apply, hp i i le_rfl, add_zero, Matrix.one_apply_eq]
end PositivityTheory.AdelicQuotientData.PKLt1

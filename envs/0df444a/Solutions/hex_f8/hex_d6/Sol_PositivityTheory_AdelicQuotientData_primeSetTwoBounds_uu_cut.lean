-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.primeSetTwoBounds.uu_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:38.427363+00:00
-- url     : https://prove2.me/submissions/06a558d6-a176-4815-969e-04a45265e521

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
import Theorems.hex_79.hex_79.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_cut_apply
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
variable {ψ : AddChar (Ad E) ℂ}
namespace PositivityTheory.AdelicQuotientData.primeSetTwoBounds
theorem _root_.solution {j : ℕ} {u : GA E k} (hu : UU j u) : UU (j + 1) (cut j u) := by
  refine ⟨fun i c hc => ?_, fun i => ?_, fun i c hc => ?_⟩
  · rw [cut_apply hu]; split_ifs
    · rfl
    · exact hu.1 i c hc
  · rw [cut_apply hu, if_neg (by omega)]; exact hu.2.1 i
  · rw [cut_apply hu]
    split_ifs with h
    · rw [Matrix.one_apply_ne]; intro e; subst e; omega
    · rcases Nat.lt_or_ge (c : ℕ) j with h' | h'
      · exact hu.2.2 i c h'
      · have hc' : (c : ℕ) = j := by omega
        rcases lt_trichotomy (i : ℕ) c with h2 | h2 | h2
        · exact absurd ⟨by omega, hc'⟩ h
        · have : i = c := Fin.ext h2
          subst this; rw [hu.2.1, Matrix.one_apply_eq]
        · rw [hu.1 i c h2, Matrix.one_apply_ne]; intro e; subst e; omega
end PositivityTheory.AdelicQuotientData.primeSetTwoBounds

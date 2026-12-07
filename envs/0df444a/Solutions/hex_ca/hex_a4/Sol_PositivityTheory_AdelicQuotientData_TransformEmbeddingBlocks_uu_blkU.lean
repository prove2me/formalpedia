-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks.uu_blkU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:07:15.309919+00:00
-- url     : https://prove2.me/submissions/d11ed30f-38f9-4981-9df0-d66d430c023d

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquiv
import Definitions.hex_45.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TransformEmbeddingBlocks
import Theorems.hex_54.hex_07.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_blkU_apply_of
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
open PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
theorem _root_.solution {a j i : ℕ} (hj : j ≤ i) (y : UnipotentBlockColumnIndex a i i → Ad E) : UU j (blkU y : GA E a) := by
  refine ⟨fun r c h => ?_, fun r => ?_, fun r c h => ?_⟩
  · rw [blkU_apply_of _ _ _ ?_, Matrix.one_apply_ne (ne_of_gt h)]
    rintro t ⟨e1, e2⟩
    have := t.2
    subst e1 e2
    rw [Fin.lt_def] at h
    omega
  · rw [blkU_apply_of _ _ _ ?_, Matrix.one_apply_eq]
    rintro t ⟨e1, e2⟩
    have := t.2
    have e3 : (t.1.1 : ℕ) = t.1.2 := by rw [e1, e2]
    omega
  · rw [blkU_apply_of _ _ _ ?_]
    rintro t ⟨e1, e2⟩
    have := t.2
    subst e1 e2
    omega
end PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks

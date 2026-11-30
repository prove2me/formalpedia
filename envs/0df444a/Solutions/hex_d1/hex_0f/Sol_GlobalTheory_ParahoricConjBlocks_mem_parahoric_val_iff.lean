-- Prove2me | solution 1 for GlobalTheory.ParahoricConjBlocks.mem_parahoric_val_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:33.4588+00:00
-- url     : https://prove2.me/submissions/07dfd6b9-60f1-4138-b197-b00907167286

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Theorems.hex_da.hex_2a.Thm_GlobalTheory_ParahoricConjBlocks_mem_KO_val_iff
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_ParahoricConjBlocks_val_det_iff_of_lower
import Theorems.hex_80.hex_22.Thm_GlobalTheory_IndefiniteRowSideFullHecke_VolumeFlatSection_mem_parahoric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ParahoricConjBlocks
theorem _root_.solution {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (y : Matrix (A ⊕ D) (A ⊕ D) k) :
    y ∈ Units.val '' (parahoric k A D : Set (GL (A ⊕ D) k)) ↔
      y.toBlocks₁₁ ∈ Units.val '' (KO k A : Set (GL A k)) ∧ (∀ i j, valuation k (y.toBlocks₁₂ i j) ≤ 1) ∧
      (∀ i j, valuation k (y.toBlocks₂₁ i j) < 1) ∧ y.toBlocks₂₂ ∈ Units.val '' (KO k D : Set (GL D k)) := by
  have step : y ∈ Units.val '' (parahoric k A D : Set (GL (A ⊕ D) k)) ↔
      y ∈ Units.val '' (KO k (A ⊕ D) : Set (GL (A ⊕ D) k)) ∧ ∀ i j, valuation k (y (.inr i) (.inl j)) < 1 := by
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, (mem_parahoric.1 hg).1, rfl⟩, (mem_parahoric.1 hg).2⟩
    · rintro ⟨⟨g, hg, rfl⟩, h⟩
      exact ⟨g, mem_parahoric.2 ⟨hg, h⟩, rfl⟩
  rw [step, mem_KO_val_iff, mem_KO_val_iff, mem_KO_val_iff]
  constructor
  · rintro ⟨⟨hi, hd⟩, hl⟩
    have hd' := (val_det_iff_of_lower y hi hl).1 hd
    exact ⟨⟨fun i j => hi _ _, hd'.1⟩, fun i j => hi _ _, hl, ⟨fun i j => hi _ _, hd'.2⟩⟩
  · rintro ⟨⟨h11, d11⟩, h12, hl, ⟨h22, d22⟩⟩
    have hi : ∀ i j, valuation k (y i j) ≤ 1 := by
      rintro (i | i) (j | j)
      · exact h11 i j
      · exact h12 i j
      · exact (hl i j).le
      · exact h22 i j
    exact ⟨⟨hi, (val_det_iff_of_lower y hi hl).2 ⟨d11, d22⟩⟩, hl⟩
end GlobalTheory.ParahoricConjBlocks

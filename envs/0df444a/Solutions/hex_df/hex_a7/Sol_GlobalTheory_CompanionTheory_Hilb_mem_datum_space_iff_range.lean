-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hilb.mem_datum_space_iff_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:46:23.32701+00:00
-- url     : https://prove2.me/submissions/32b484de-6af5-4190-a9d0-2772c39b57aa

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
import Theorems.hex_a9.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_mem_datumV_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs.Hilb
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace GlobalTheory.CompanionTheory.Hilb
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ) (x : L2 ε) :
    x ∈ V1 ε Ψ ↔ ∃ v : T.V, x = uniformisationL2 ε Ψ T.w v := by
  unfold V1
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv⟩ := (mem_datumV_iff hP T.w y).1 hy
    exact ⟨v, hv⟩
  · rintro ⟨v, rfl⟩
    refine ⟨⟨uniformisationL2 ε Ψ T.w v, datumEmbedding_mem_smooth hP T.w v⟩, ?_, rfl⟩
    exact (mem_datumV_iff hP T.w _).2 ⟨v, rfl⟩
end GlobalTheory.CompanionTheory.Hilb

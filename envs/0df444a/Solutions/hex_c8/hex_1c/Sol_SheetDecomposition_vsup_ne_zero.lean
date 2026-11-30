-- Prove2me | solution 1 for SheetDecomposition.vsup_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:22:04.724697+00:00
-- url     : https://prove2.me/submissions/ce1b2302-1b54-4e5a-aab4-83eb3d872eb2

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_36.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI.I4
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {K'' : Type} [Fintype K''] {ι'' : K'' → Type}
  [∀ b, Fintype (ι'' b)]
namespace SheetDecomposition
theorem _root_.solution (O : ValuationSubring Ω) {y : (Σ b, ι b) → Ω} {b : K} (h : ∃ i, y ⟨b, i⟩ ≠ 0) :
    (Finset.univ.sup fun i => O.valuation (y ⟨b, i⟩)) ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro h0
  have h1 : O.valuation (y ⟨b, i⟩) ≤ Finset.univ.sup fun i => O.valuation (y ⟨b, i⟩) :=
    Finset.le_sup (f := fun i => O.valuation (y ⟨b, i⟩)) (Finset.mem_univ i)
  rw [h0] at h1
  exact hi ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
end SheetDecomposition

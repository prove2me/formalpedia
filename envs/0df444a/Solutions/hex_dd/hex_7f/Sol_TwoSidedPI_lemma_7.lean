-- Prove2me | solution 1 for TwoSidedPI.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:21:24.930197+00:00
-- url     : https://prove2.me/submissions/09681e97-2a02-457f-a8cb-e808a4f6e7ae

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB
import Definitions.hex_52.hex_98.Def_TwoSidedPI_Prices
import Theorems.hex_ee.hex_26.Thm_TwoSidedPI_lemma_6

open MeasureTheory TwoSidedPI

theorem solution {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (i : B) (T T' : Finset S) (hT : T' ⊆ T) (AB AB' : Finset B) (r r' : ℕ)
    (hAB : AB ⊆ AB') (hr : r' ≤ r) (hi : i ∉ AB') :
    T.inf (fun j => price M D AB r i j) ≤ T'.inf (fun j => price M D AB' r' i j) := by
  refine Finset.le_inf (fun j hj => ?_)
  exact le_trans (Finset.inf_le (hT hj)) (lemma_6 M hE D hD0 hDi i j AB AB' r r' hAB hr hi)

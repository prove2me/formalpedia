-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_minimal_kStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:05:07.64285+00:00
-- url     : https://prove2.me/submissions/3eb01b5d-c27b-4003-b525-14bee61e934c

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {X : Type*} [AddCommGroup X] [Module ℂ X] {ε : Fin n → Bool}
    {A : Fin n → Fin n → Module.End ℂ X} {S : Submodule ℂ X} (hfd : FiniteDimensional ℂ S)
    (hS : IsKStableSub ε A S) (hne : S ≠ ⊥) :
    ∃ W ≤ S, W ≠ ⊥ ∧ IsKStableSub ε A W ∧
      ∀ W' : Submodule ℂ X, W' ≤ W → IsKStableSub ε A W' → W' = ⊥ ∨ W' = W := by
  classical
  have hex : ∃ d, ∃ W : Submodule ℂ X, W ≤ S ∧ W ≠ ⊥ ∧ IsKStableSub ε A W ∧ Module.finrank ℂ W = d :=
    ⟨_, S, le_rfl, hne, hS, rfl⟩
  obtain ⟨W, hWS, hW0, hWst, hWd⟩ := Nat.find_spec hex
  refine ⟨W, hWS, hW0, hWst, fun W' hW'W hW'st => ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hlt : W' < W := lt_of_le_of_ne hW'W h2
  haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWS
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  exact Nat.find_min hex (by rw [← hWd]; exact hr) ⟨W', hW'W.trans hWS, h1, hW'st, rfl⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK

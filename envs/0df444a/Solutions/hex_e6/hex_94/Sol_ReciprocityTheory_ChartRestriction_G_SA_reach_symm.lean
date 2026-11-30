-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.SA.reach_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T15:08:56.246424+00:00
-- url     : https://prove2.me/submissions/b2091a6a-41e8-40b3-9874-6d8d8e293eb5

import Mathlib
import Definitions.hex_93.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_ConjMemEichSet
import Definitions.hex_7b.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_ReachableFixingAddSmulSecond
import Theorems.hex_77.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_SA_good_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.SA
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K] {σ : K →+* K}
  {J : Matrix ι ι K}
variable (hσ : ∀ x, σ (σ x) = x) (hJ : Jᵀ = J.map σ) {e f : ι → K} (he : hf σ J e e = 0)
  (hff : hf σ J f f = 0) (hef : hf σ J e f = 1) {s : ℕ} {a : Fin s → ι → K}
  (hae : ∀ j, hf σ J (a j) e = 0) (haf : ∀ j, hf σ J (a j) f = 0)
include hσ hJ he hff hef
namespace ReciprocityTheory.ChartRestriction.G.SA
theorem _root_.solution {b b' : ι → K} (h : Reach σ J e f a b b') : Reach σ J e f a b' b := by
  obtain ⟨p, hp, ha, hb⟩ := h
  obtain ⟨g', hg', hg'p, -⟩ : ∃ g' ∈ Good σ J e f, g' * p = 1 ∧ p * g' = 1 := by
    apply good_inv <;> assumption
  refine ⟨g', hg', fun j => ?_, ?_⟩
  · conv_lhs => rw [← ha j]
    rw [Matrix.mulVec_mulVec, hg'p, Matrix.one_mulVec]
  · rw [← hb, Matrix.mulVec_mulVec, hg'p, Matrix.one_mulVec]
end ReciprocityTheory.ChartRestriction.G.SA

-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.det_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:02:28.767471+00:00
-- url     : https://prove2.me/submissions/9df0d2c5-51cd-450a-bfe5-702de2037d6b

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
theorem _root_.solution (i j : Fin r) (hji : j < i) (s : ℂ) : (1 + Eij i j s).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Eij, Matrix.of_apply]
    rw [if_neg, add_zero]
    rintro ⟨rfl, rfl⟩
    exact lt_irrefl _ hji
  · intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.add_apply, Eij, Matrix.of_apply]
    rw [Matrix.one_apply_ne (ne_of_lt hab'), if_neg, add_zero]
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hji hab'
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MG

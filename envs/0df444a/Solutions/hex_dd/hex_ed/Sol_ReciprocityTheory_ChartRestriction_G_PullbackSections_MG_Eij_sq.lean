-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.Eij_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:02:20.543373+00:00
-- url     : https://prove2.me/submissions/bd177982-71f8-457d-9678-48bd3e09da99

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
import Theorems.hex_8d.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_Eij_mul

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
theorem _root_.solution (i j : Fin r) (hij : i ≠ j) (s : ℂ) : Eij i j s * Eij i j s = 0 := by
  ext a b
  rw [Eij_mul]
  simp [Eij, Ne.symm hij]
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MG

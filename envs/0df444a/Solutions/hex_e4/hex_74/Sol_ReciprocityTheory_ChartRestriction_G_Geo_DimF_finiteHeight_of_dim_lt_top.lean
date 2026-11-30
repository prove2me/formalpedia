-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.DimF.finiteHeight_of_dim_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:48:23.851041+00:00
-- url     : https://prove2.me/submissions/86111ea7-2ada-4b4f-8fe2-5dae46c40691

import Mathlib
import Definitions.hex_bb.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.DimF
variable {A : Type*} [CommRing A]
namespace ReciprocityTheory.ChartRestriction.G.Geo.DimF
theorem _root_.solution {B : Type*} [CommRing B] (I : Ideal B) (hI : I ≠ ⊤)
    (h : ringKrullDim B < ⊤) : I.FiniteHeight := by
  refine Ideal.FiniteHeight.mk (Or.inr fun htop => ?_)
  have h1 := Ideal.height_le_ringKrullDim_of_ne_top hI
  rw [htop] at h1
  have h2 := lt_of_le_of_lt h1 h
  simp at h2
end ReciprocityTheory.ChartRestriction.G.Geo.DimF

-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.DVR.GC.evalTop_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:05:03.56585+00:00
-- url     : https://prove2.me/submissions/3922237f-c76b-4978-a9b7-90c37322031b

import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_69.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadTie
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.GC
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing
theorem solution {A : Type} [CommRing A] (y : Γ(Spec (CommRingCat.of A), ⊤)) :
    evalTop ⊤ rfl y = (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom y := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega

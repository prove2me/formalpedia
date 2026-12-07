-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht.over_appTop_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:16:23.904483+00:00
-- url     : https://prove2.me/submissions/a8ee5f75-759e-4610-80bb-721b2588077d

import Definitions.hex_fc.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_SplitTori_SplitTorusIsCommMonObjSt
import Definitions.hex_f0.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsaRos
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_Torus2GammaBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj TensorProduct
open AddMonoidAlgebra
open ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
variable {S : Scheme.{u}}
theorem solution {W Z V : Over S} (p : W ⟶ Z) (q : Z ⟶ V) (x : Γ(V.left, ⊤)) :
    p.left.appTop.hom (q.left.appTop.hom x) = (p ≫ q).left.appTop.hom x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

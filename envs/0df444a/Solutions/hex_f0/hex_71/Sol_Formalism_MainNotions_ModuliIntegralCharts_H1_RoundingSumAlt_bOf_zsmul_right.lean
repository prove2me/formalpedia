-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt.bOf_zsmul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:09:06.549814+00:00
-- url     : https://prove2.me/submissions/408916e9-3aad-4927-bd83-1a244e39236f

import Definitions.hex_4d.hex_61.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FramedFamilyStatement
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_de.hex_77.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RoundingSum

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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {Q : D.toPre.X → ℤ}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
theorem _root_.solution (hϖ : Irreducible ϖ) (hQ : IsQ D.toPre ϖ Q) (a : ℤ) (b v : D.toPre.X) :
    bOf D.toPre Q v (a • b) = a * bOf D.toPre Q b v := by
  rw [bOf_comm]
  have h := map_zsmul (AddMonoidHom.mk' (fun x => bOf D.toPre Q x v) (fun x y => bOf_add_left (hϖ := hϖ) (D := D) (Q := Q) (hQ := hQ) x y v)) a b
  simpa using h
end Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt

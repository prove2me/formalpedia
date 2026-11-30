-- Prove2me | solution 1 for Formalism.L2.Geo.inter_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:43:45.299012+00:00
-- url     : https://prove2.me/submissions/2d961170-d6ea-4e85-9ada-4a33036bae0c

import Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)}
  {ng : NgPkg}
namespace Formalism.L2.Geo
theorem _root_.solution (G : DV.Geo D.what₂.LL) {Y Y' : G.Var} (h : Y = Y') (a : G.Dv Y) (a' : G.Dv Y')
    (ha : HEq a a') : G.inter Y (fun _ => a) = G.inter Y' (fun _ => a') := by
  subst h
  rw [eq_of_heq ha]
end Formalism.L2.Geo

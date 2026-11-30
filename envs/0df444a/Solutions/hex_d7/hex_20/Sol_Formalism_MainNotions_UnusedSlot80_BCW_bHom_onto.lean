-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCW.bHom_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:04:08.955536+00:00
-- url     : https://prove2.me/submissions/ec8922df-45eb-4b4d-bf14-2fab3f6af426

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Theorems.hex_8a.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_BCW_bf_onto
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL LL' O O' : Type} [Field Qp] [Field LL]
  [Field LL'] [Algebra Qp LL] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
  [TopologicalSpace LL] [TopologicalSpace LL'] [IsTopologicalRing LL'] [CommRing O] [IsDomain O]
  [Algebra O LL] [IsFractionRing O LL] [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL']
  [IsScalarTower O O' LL'] [IsScalarTower O LL LL']
namespace Formalism.MainNotions.UnusedSlot80.BCW
theorem _root_.solution (hc : Continuous (algebraMap LL LL')) (hO' : Function.Injective (algebraMap O' LL'))
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (hF : F.Onto) : (bHom (O' := O') hc hO' F).Onto :=
  fun y hy => bf_onto (O' := O') hF y hy
end Formalism.MainNotions.UnusedSlot80.BCW

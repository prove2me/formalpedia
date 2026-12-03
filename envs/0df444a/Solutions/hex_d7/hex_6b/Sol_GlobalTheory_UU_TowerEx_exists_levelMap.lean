-- Prove2me | solution 1 for GlobalTheory.UU.TowerEx.exists_levelMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:57:01.643029+00:00
-- url     : https://prove2.me/submissions/87a09572-1636-460d-b779-64544dc3ea1e

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_e6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenPull
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_UU_TowerEx_isGrpPullback_thickMap
import Theorems.hex_4d.hex_28.Thm_GlobalTheory_UU_TowerEx_exists_isCPMap_thickMap
import Theorems.hex_1f.hex_c0.Thm_GlobalTheory_GroupConn_connectedSpace_group
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_53.hex_dd.Thm_GlobalTheory_SplitTorus_connectedSpace_of_isLocalRing
import Theorems.hex_0a.hex_25.Thm_GlobalTheory_UU_TowerEx_exists_transition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.TowerEx
namespace GlobalTheory.UU.TowerEx
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {G : Over (Spec (CommRingCat.of V))}
    [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G) {P : CP G} {X : Type} [AddCommGroup X] [Module.Free ℤ X] {e : ℕ}
    (l : Lev (IsLocalRing.maximalIdeal V) P X e) (l' : Lev (IsLocalRing.maximalIdeal V) P X (e + 1))
    (h : TorusCompat (thickTrans V _ e) (thickMap V _ e G) l.Q.i l'.Q.i) :
    ∃ β : l.Q.B.left ⟶ l'.Q.B.left, IsCPPullback l.D.M l'.D.M (thickTrans V _ e) β ∧
      l.Q.q.left ≫ β = thickMap V _ e G ≫ l'.Q.q.left := by
  have := hG.smooth
  have := hG.geomConnected
  have : Smooth (thickObj V (IsLocalRing.maximalIdeal V) e G).hom := by
    show Smooth (pullback.snd _ _); infer_instance
  have : GeometricallyConnected (thickObj V (IsLocalRing.maximalIdeal V) e G).hom := by
    show GeometricallyConnected (pullback.snd _ _); infer_instance
  have : ConnectedSpace (Spec (CommRingCat.of (V ⧸ IsLocalRing.maximalIdeal V ^ (e + 1)))) :=
    SplitTorus.connectedSpace_of_isLocalRing _
  have := (GroupConn.connectedSpace_group _ (thickObj V (IsLocalRing.maximalIdeal V) e G)).1
  obtain ⟨_, hP⟩ := exists_isCPMap_thickMap l.lev l'.lev
  exact exists_transition (isGrpPullback_thickMap _ e G) hP h l'.D l.D
end GlobalTheory.UU.TowerEx

-- Prove2me | solution 1 for GlobalTheory.CubCompare.isWeightGen_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:23:34.226785+00:00
-- url     : https://prove2.me/submissions/beed8c33-bbc7-433a-bd3d-73aca3a967ad

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight
import Theorems.hex_36.hex_6b.Thm_GlobalTheory_CubCompare_charV_neg
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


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
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubCompare
variable {S S' : Scheme.{0}}
variable {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G]
namespace GlobalTheory.CubCompare
theorem _root_.solution {i : splitTorus S X ⟶ G} {χ : X} {Y : Scheme.{0}} {M : LB Y} {K : Type} [Fintype K]
    {φ : K → (G.left ⟶ Y)} {ε : K → ℤ} {u : LB.Gen (LB.LinComb M φ ε)} (h : IsWeightGen i χ M φ ε u) :
    IsWeightGen i (-χ) M φ (fun k => -ε k) (LB.invGen M φ ε u) :=
  ⟨DVR.invGen_isGen _ _ _ _ h.gen, h.invariant, fun T z J hJ t x => by
    rw [val_inv, val_inv, h.weight T z J hJ, charV_neg, mul_inv]⟩
end GlobalTheory.CubCompare

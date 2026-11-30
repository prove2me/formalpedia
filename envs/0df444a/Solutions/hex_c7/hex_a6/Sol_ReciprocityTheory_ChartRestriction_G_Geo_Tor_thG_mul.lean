-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.thG_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:01:07.736375+00:00
-- url     : https://prove2.me/submissions/79321b6a-0564-47bf-9cf4-19930838aa0f

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_12.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_theta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {k : ℕ} {T : Over S} (W W' : ThetaGrp A L.L k T)
    (hW : W.pt ^ k = 1) (hW' : W'.pt ^ k = 1) {T' : Over S} (σ : T' ⟶ T) (y : T' ⟶ A) {z : T'.left} {J} (hJ : Good L.L z J) :
    val (LB.mulGen L.L _ _ _ _ (thG W) (LB.pullGen L.L _ _ (thG W') (translT A W.pt).left)) (lift σ y).left z J =
      val (thG W) (lift σ 1).left z J * cubN (cubV c z J) k 1 (σ ≫ W.pt) y *
        (val (thG W') (lift σ 1).left z J * cubN (cubV c z J) k 1 (σ ≫ W'.pt) ((σ ≫ W.pt) * y)) := by
  have v : ∀ (W : ThetaGrp A L.L k T), W.pt ^ k = 1 → ∀ y : T' ⟶ A, val (thG W) (lift σ y).left z J =
      val (thG W) (lift σ 1).left z J * cubN (cubV c z J) k 1 (σ ≫ W.pt) y := fun W hW y =>
    val_theta c hG hA hW (thG W) W.isGen (fun V _ h => by
      rw [Fin.prod_univ_two]
      show h _ ^ (k : ℤ) * h _ ^ (-(k : ℤ)) = _
      rw [zpow_neg, zpow_natCast, zpow_natCast]; rfl) σ y hJ
  rw [val_mul hJ, val_pull hJ, ← Over.comp_left, lift_transl, v W hW y, v W' hW' (_ * y)]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor

-- Prove2me | solution 1 for GlobalTheory.TorusCoord.val_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:07:15.551069+00:00
-- url     : https://prove2.me/submissions/dd74c85e-f5cc-4e4c-8888-e534efc10b6e

import Mathlib
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
variable {T Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (χ : D.X) {z : Z.left}
  {J : (Z.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L z J)
include hJ
namespace GlobalTheory.TorusCoord
theorem _root_.solution (τ : Z ⟶ WeightPf.Te D I e) (a : Z ⟶ thickObj R I e G) :
    val (g.t χ) ((τ ≫ g.i) * a).left z J =
      gm τ.left z ⊤ (charUnit _ D.X χ) * val (g.t χ) a.left z J := by
  have h := val_corr hJ (g.t_weight χ) (lift τ a).left
  rw [val_pull hJ, val_mul hJ, val_pull hJ, ← Over.comp_left, ← Over.comp_left, lift_snd] at h
  have e1 : lift τ a ≫ lift (fst (WeightPf.Te D I e) (thickObj R I e G) ≫ g.i) (snd _ _) ≫
      μ[thickObj R I e G] = (τ ≫ g.i) * a := by
    rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]; rfl
  rw [e1] at h
  refine h.trans (congrArg (· * _) ?_)
  refine (gm_res _ z _ (hJ.mem (K := PEmpty) PEmpty.elim (lift τ a).left) _).trans
    ((gm_pull _ _ z ⊤ trivial _).trans ?_)
  rw [← Over.comp_left, lift_fst]
end GlobalTheory.TorusCoord

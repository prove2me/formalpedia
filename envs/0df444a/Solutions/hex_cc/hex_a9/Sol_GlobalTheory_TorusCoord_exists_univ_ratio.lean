-- Prove2me | solution 1 for GlobalTheory.TorusCoord.exists_univ_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:41:00.046051+00:00
-- url     : https://prove2.me/submissions/b1710b26-8cd1-4ae9-b7dd-3c13506a076f

import Mathlib
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Theorems.hex_90.hex_62.Thm_GlobalTheory_TorusCoord_val_lhs
import Theorems.hex_ef.hex_18.Thm_GlobalTheory_TorusCoord_val_rhs
import Theorems.hex_3e.hex_e8.Thm_GlobalTheory_TorusCoord_exists_ratio_points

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
namespace GlobalTheory.TorusCoord
theorem _root_.solution (χ : D.X) :
    ∃ ρ : Γ((thickObj R I e G ⊗ thickObj R I e G).left, ⊤)ˣ,
      ∀ (Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (a b : Z ⟶ thickObj R I e G)
      (z : Z.left) (J : (Z.left ⟶ D.P.A.left) → D.P.L.ι), Good D.P.L z J →
      val (g.t χ) (a * b).left z J * cubeVal g χ z J a b =
        gm (lift a b).left z ⊤ ρ * (val (g.t χ) a.left z J * val (g.t χ) b.left z J) := by
  obtain ⟨ρ, hρ⟩ := exists_ratio_points g (fst (thickObj R I e G) (thickObj R I e G)) (snd _ _) χ
  refine ⟨ρ, fun Z a b z J hJ => ?_⟩
  have := ((val_lhs g χ hJ _ _ (lift a b)).symm.trans (hρ _ (lift a b).left z J hJ)).trans
    (congrArg (_ * ·) (val_rhs g χ hJ _ _ (lift a b)))
  rwa [lift_fst, lift_snd] at this
end GlobalTheory.TorusCoord

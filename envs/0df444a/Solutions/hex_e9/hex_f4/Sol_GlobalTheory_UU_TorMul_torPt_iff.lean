-- Prove2me | solution 1 for GlobalTheory.UU.TorMul.torPt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:11:12.437371+00:00
-- url     : https://prove2.me/submissions/2380097f-cf59-48a5-8200-dd05b9e7eec6

import Mathlib
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SvalTwistOne
import Definitions.hex_02.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompOneLeft
import Theorems.hex_28.hex_ac.Thm_GlobalTheory_UU_TorMul_gs_scal
import Theorems.hex_e9.hex_26.Thm_GlobalTheory_UU_TorMul_comp_one_left
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.TorMul
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.UU.TorMul
theorem _root_.solution (U : PreU I D A G) {W : Type} [CommRing W] [Algebra R W] (a : Multiplicative D.X →* Wˣ)
    (x : TA R W ⟶ G) : U.TorPt a x ↔ ∀ (e : ℕ) (T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
      (ρ : (Over.map (thick R I e)).obj T ⟶ TA R W) (y : T ⟶ thickObj R I e G),
      push I e G T y = ρ ≫ x → Coord (U.gt e) ρ.left a y := by
  constructor
  · intro h e T ρ y hy
    obtain ⟨h₁, h₂⟩ := h e T.left ρ.left y.left (congrArg (fun q => q.left) hy)
    refine ⟨Over.OverMorphism.ext (h₁.trans (comp_one_left D.P.A ρ)),
      fun χ z J hJ => Units.ext ((h₂ χ z J hJ).trans (gs_scal _ _ _))⟩
  · intro h e Z r xe hx
    let T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) := Over.mk (xe ≫ (thickObj R I e G).hom)
    have hw : r ≫ (TA R W).hom = (xe ≫ (thickObj R I e G).hom) ≫ thick R I e := by
      rw [← Over.w x, ← Category.assoc, ← hx, Category.assoc, Category.assoc]
      exact congrArg (xe ≫ ·) (Over.w (fstG I e G))
    let ρ : (Over.map (thick R I e)).obj T ⟶ TA R W := Over.homMk r hw
    let y : T ⟶ thickObj R I e G := Over.homMk xe rfl
    obtain ⟨h₁, h₂⟩ := h e T ρ y (Over.OverMorphism.ext hx)
    exact ⟨(congrArg (fun q => q.left) h₁).trans (comp_one_left D.P.A ρ).symm,
      fun χ z J hJ => (congrArg Units.val (h₂ χ z J hJ)).trans (gs_scal _ _ _).symm⟩
end GlobalTheory.UU.TorMul

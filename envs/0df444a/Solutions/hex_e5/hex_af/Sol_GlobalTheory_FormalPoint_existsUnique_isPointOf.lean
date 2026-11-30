-- Prove2me | solution 1 for GlobalTheory.FormalPoint.existsUnique_isPointOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:32:48.322427+00:00
-- url     : https://prove2.me/submissions/2bd1f0f3-f9fa-4494-b8b2-72e23b2afe3a

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_1a.hex_67.Thm_GlobalTheory_FormalPoint_exists_hasCoords
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_3a.hex_6b.Thm_GlobalTheory_FormalPoint_reduction_fstG
import Theorems.hex_2b.hex_0b.Thm_GlobalTheory_FormalPoint_isPointOf_iff_reduction
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_existsUnique_over_of_isAdicFamily
import Theorems.hex_36.hex_92.Thm_P2M_GlobalTheory_adicLevelMap___951f147d84c7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] (I : Ideal R) {S : Type} [CommRing S] (φ : R →+* S)
variable {φ} {G : Over (Spec (CommRingCat.of R))}
variable {I} [IsDomain R] {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable [IsLocalRing S]
namespace GlobalTheory.FormalPoint
theorem _root_.solution [IsAdicComplete (I.map φ) S] (g : GtPt D.toPre (Over.mk (spMap φ))) :
    ∃! x : Over.mk (spMap φ) ⟶ G, IsPointOf U g x := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ h h' => h.unique h'
  choose y hy using fun e =>
    exists_hasCoords U e g (adicLevelι (I.map φ) (e + 1)) (levelMap I φ e) (levelMap_thick I φ e)
  have hf : IsAdicFamily (I.map φ) fun e => y e ≫ (fstG I e G).left := fun e => by
    have h₁ := (hy (e + 1)).comp (adicLevelMap (I.map φ) (Nat.le_succ (e + 1)))
    have h₂ : adicLevelMap (I.map φ) (Nat.le_succ (e + 1)) ≫ adicLevelι (I.map φ) (e + 1 + 1) =
      adicLevelι (I.map φ) (e + 1) := adicLevelMap_ι _ _
    have h₃ : HasCoords U (e + 1) g (adicLevelι (I.map φ) (e + 1))
      (adicLevelMap (I.map φ) (Nat.le_succ (e + 1)) ≫ y (e + 1)) := h₂ ▸ h₁
    have h₄ : thickMap R I e G ≫ (fstG I (e + 1) G).left = (fstG I e G).left :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fstG I (e + 1) G).left) (h₃.unique (hy e).succ)).trans
      ((Category.assoc _ _ _).trans (congrArg _ h₄)))
  obtain ⟨x, ⟨hx₁, hx₂⟩, -⟩ := existsUnique_over_of_isAdicFamily (spMap φ) G.hom hf fun e => by
    have h₁ : (fstG I e G).left ≫ G.hom = (U.gt e).pG.left ≫ D.toPre.P.A.hom :=
      (Over.w (fstG I e G)).trans (Over.w (U.gt e).pG).symm
    exact (Category.assoc _ _ _).trans ((congrArg _ h₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ D.toPre.P.A.hom) (hy e).1).trans ((Category.assoc _ _ _).trans (congrArg _ (Over.w g.b))))))
  refine ⟨Over.homMk x hx₁, (isPointOf_iff_reduction U g _).2 fun e => ?_⟩
  have : reduction I (Over.homMk x hx₁ : Over.mk (spMap φ) ⟶ G) e = y e := by
    rw [← cancel_mono (fstG I e G).left, reduction_fstG]
    exact hx₂ e
  rw [this]
  exact hy e
end GlobalTheory.FormalPoint

-- Prove2me | solution 1 for GlobalTheory.PeriodPoint.weilIs_of_double
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:39.562803+00:00
-- url     : https://prove2.me/submissions/cf333e07-ab41-462b-a114-86c492587c80

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_7c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_HolFamilyOfIsPullback
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsConstOfCover
import Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_WeilIsExpRiemannForm
import Definitions.hex_fb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsOfDouble
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_79.hex_0b.Thm_GlobalTheory_weilIs_along_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PeriodPoint
open CechPic
namespace GlobalTheory.PeriodPoint
theorem _root_.solution (laws : Out.Laws) (Q Q' : Out.PolAV (Sp ℂ)) [IsCommMonObj Q.A] (ψ : Q.A ⟶ Q'.A) [IsMonHom ψ]
    (h : LBIso (lbPow Q.L 4) (Q'.L.pull ψ.left)) (k : ℕ) (x y : 𝟙_ (Over (Sp ℂ)) ⟶ Q.A) (c : Γ((𝟙_ (Over (Sp ℂ))).left, ⊤)ˣ)
    (hx : (x ≫ ψ) ^ k = 1) (hy : (y ≫ ψ) ^ k = 1) (hc : Out.WeilIs Q.A Q.L ((k * 4 : ℕ) : ℤ) x y c) :
    Out.WeilIs Q'.A Q'.L k (x ≫ ψ) (y ≫ ψ) c := by
  obtain ⟨c', hc', -⟩ := (laws.weil _ Q' k _).1 _ _ hx hy
  have h₁ := (weilIs_along_hom laws.globalFns _ Q.A Q'.A ψ Q.L Q'.L 4 k _ x y c' c' Q.isAb Q'.isAb Q.isLB Q'.isLB
    inferInstance h hc').1
  rw [Nat.cast_mul] at hc
  rwa [CommutatorPairing.weilIs_unique laws.globalFns Q.isAb Q.isLB hc h₁]
end GlobalTheory.PeriodPoint

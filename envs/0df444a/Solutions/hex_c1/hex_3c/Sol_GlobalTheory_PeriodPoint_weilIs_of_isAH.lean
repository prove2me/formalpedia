-- Prove2me | solution 1 for GlobalTheory.PeriodPoint.weilIs_of_isAH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:09:32.761631+00:00
-- url     : https://prove2.me/submissions/6a139237-3335-452f-8472-0ef96091d091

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
import Theorems.hex_3e.hex_d5.Thm_GlobalTheory_ThetaGroupFrame_thetaGrp_in_frame
import Theorems.hex_af.hex_cb.Thm_GlobalTheory_WeilExp_weilIs_exp_riemannForm
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_existsUnique_point_of_ringHom
import Theorems.hex_2d.hex_81.Thm_GlobalTheory_holFamily_lift
import Theorems.hex_9e.hex_b1.Thm_GlobalTheory_isReduced_of_smooth_complex
import Theorems.hex_ad.hex_8c.Thm_P2M_GlobalTheory_ComplexPoints_eq_of_valAt__eq_437ab7d0d2f0
import Theorems.hex_2c.hex_8c.Thm_P2M_GlobalTheory_eq_of_valAt__eq_229a7b1c0d79
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1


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
theorem _root_.solution (laws : Out.Laws) (Q : Out.PolAV (Sp ℂ)) {g : ℕ} (hg : Q.g = g) (u : HolUnif Q.A Q.L g)
    {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (h : u.IsAH Hm χ) (Ef : LinearMap.BilinForm ℤ u.Λ)
    (hE : ∀ a b : u.Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) (k : ℕ) (a b : u.Λ) (c : ℂˣ) (hk : 0 < k)
    (hc : (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (Ef a b : ℂ) / k)) :
    Out.WeilIs Q.A Q.L k (u.ex ((k : ℂ)⁻¹ • (a : Fin g → ℂ))) (u.ex ((k : ℂ)⁻¹ • (b : Fin g → ℂ))) (unitOn c) := by
  subst hg
  have hval := @valAt'_rules
  have hvalaff := @existsUnique_point_of_ringHom
  exact WeilExp.weilIs_exp_riemannForm laws.weil hval (@eq_of_valAt'_eq hval hvalaff) @isReduced_of_smooth_complex
    (ThetaGroupFrame.thetaGrp_in_frame hval (@holFamily_lift hval)) Q u Hm χ Ef ⟨h.1, h.2.2.1, hE, h.2.2.2⟩ k a b c hk hc
end GlobalTheory.PeriodPoint

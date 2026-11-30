-- Prove2me | solution 1 for GlobalTheory.VeryAmpleJet.exists_cutting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:59:04.410333+00:00
-- url     : https://prove2.me/submissions/82efd7f3-12ef-4972-bb2b-9a2a1e181350

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSymmetricInterpolating
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_a7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsSquareDetComparisonScaleSec
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Theorems.hex_66.hex_d0.Thm_GlobalTheory_VeryAmpleJet_isUnit_valH
import Theorems.hex_e9.hex_85.Thm_GlobalTheory_VeryAmpleJet_eq_of_valH_eq
import Theorems.hex_fd.hex_10.Thm_GlobalTheory_VeryAmpleJet_valH_cst_eq
import Theorems.hex_c0.hex_ac.Thm_GlobalTheory_VeryAmpleJet_valH_rs
import Theorems.hex_83.hex_72.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_eq
import Theorems.hex_29.hex_39.Thm_GlobalTheory_PointInterp_top_le_iff
import Theorems.hex_70.hex_78.Thm_GlobalTheory_PointInterp_top_le_nonzeroLocus_iff
import Theorems.hex_4b.hex_29.Thm_GlobalTheory_PointInterp_valueAt_cst
import Theorems.hex_3c.hex_8b.Thm_GlobalTheory_PointInterp_valueAt_ne_zero_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.VeryAmpleJet
open GlobalTheory.KeyKa.EtBaseChange GlobalTheory.PointInterp
variable {T K : Type} [CommRing T] [Field K] {X : Scheme.{0}}
namespace GlobalTheory.VeryAmpleJet
theorem _root_.solution (f : X ⟶ Sp K) {H : LB X} {m : ℕ} {s : Fin (m + 1) → LB.Sec H} (hs : VeryAmpleBy f H s)
    (p : Sp K ⟶ X) (hp : p ≫ f = 𝟙 _) (l : H.ι) (hl : ⊤ ≤ p ⁻¹ᵁ H.U l) :
    (∃ σ : LB.Sec H, valT p (H.U l) (σ.f l) ≠ 0) ∧
    ∃ t : Fin (m + 1) → LB.Sec H, (∀ j, valT p (H.U l) ((t j).f l) = 0) ∧
      ∀ w w' : Sp T ⟶ X, w ≫ f = w' ≫ f → (∀ U, ⊤ ≤ p ⁻¹ᵁ U → ⊤ ≤ w ⁻¹ᵁ U) → (∀ U, ⊤ ≤ p ⁻¹ᵁ U → ⊤ ≤ w' ⁻¹ᵁ U) →
        (∀ j, valT w (H.U l) ((t j).f l) = 0) → (∀ j, valT w' (H.U l) ((t j).f l) = 0) → w = w' := by
  let z : Spec (CommRingCat.of K) := (default : PrimeSpectrum K)
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1
    (show p z ∈ ⨆ i, Out.nonzeroLocus (s i) by rw [hs.1]; trivial)
  have hpa := (PointInterp.top_le_iff p _ z).2 ha
  obtain ⟨haff, r, hr, hsurj⟩ := hs.2 a
  have h0 := (top_le_nonzeroLocus_iff (s a) p l hl).1 hpa
  have hb := (valueAt_ne_zero_iff p _ hl _).1 h0
  have key : ∀ {T : Type} [CommRing T] (w : Sp T ⟶ X) (hwa : ⊤ ≤ w ⁻¹ᵁ Out.nonzeroLocus (s a))
      (hwl : ⊤ ≤ w ⁻¹ᵁ H.U l) (j) (c : K),
      valT w (H.U l) ((subMulSec f (s j) (s a) c).f l) =
        (valH w _ hwa (r j) - valH w _ hwa (AbLaw.cst f _ c)) * valH w _ hwl ((s a).f l) := by
    intro T _ w hwa hwl j c
    have hm : ⊤ ≤ w ⁻¹ᵁ (Out.nonzeroLocus (s a) ⊓ H.U l) := le_inf hwa hwl
    have e := congrArg (valH w _ hm) (hr j l)
    rw [map_mul, valH_rs w _ hm hwl, valH_rs w _ hm hwl, valH_rs w _ hm hwa] at e
    rw [valT_eq w _ hwl]
    change valH w _ hwl ((s j).f l - AbLaw.cst f _ c * (s a).f l) = _
    rw [map_sub, map_mul, e, sub_mul, valH_cst_eq f w w rfl _ _ hwl hwa]
  refine ⟨⟨s a, (valT_eq p _ hl _).trans_ne h0⟩,
    fun j => subMulSec f (s j) (s a) (valueAt p _ hpa (r j)), fun j => ?_, fun w w' e hw hw' h h' => ?_⟩
  · rw [key p hpa hl]
    exact mul_eq_zero_of_left (sub_eq_zero.2 (valueAt_cst f p hp _ hpa _).symm) _
  · have aux : ∀ (w : Sp T ⟶ X) (hw : ∀ U, ⊤ ≤ p ⁻¹ᵁ U → ⊤ ≤ w ⁻¹ᵁ U) (j) (c : K),
        valT w (H.U l) ((subMulSec f (s j) (s a) c).f l) = 0 →
        valH w _ (hw _ hpa) (r j) = valH w _ (hw _ hpa) (AbLaw.cst f _ c) := fun w hw j c h => by
      rw [key w (hw _ hpa) (hw _ hl)] at h
      exact sub_eq_zero.1 ((isUnit_valH w _ (hw _ hl) _ (hw _ hb)).mul_left_eq_zero.1 h)
    refine eq_of_valH_eq w w' haff (hw _ hpa) (hw' _ hpa) (RingHom.ext fun x => ?_)
    obtain ⟨F, rfl⟩ := hsurj x
    induction F using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.eval₂Hom_C, valH_cst_eq f w w' e]
    | add F G hF hG => rw [map_add, map_add, map_add, hF, hG]
    | mul_X F j hF =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', map_mul, map_mul, hF, aux w hw j _ (h j), aux w' hw' j _ (h' j),
        valH_cst_eq f w w' e]
end GlobalTheory.VeryAmpleJet

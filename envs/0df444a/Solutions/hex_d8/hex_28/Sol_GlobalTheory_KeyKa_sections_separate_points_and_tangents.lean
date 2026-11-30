-- Prove2me | solution 1 for GlobalTheory.KeyKa.sections_separate_points_and_tangents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:17:32.927512+00:00
-- url     : https://prove2.me/submissions/61cce922-0c6d-4321-a65c-be04824784e9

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
import Theorems.hex_25.hex_2a.Thm_GlobalTheory_VeryAmpleJet_veryAmpleBy_of_veryAmpleAt
import Theorems.hex_c8.hex_e6.Thm_GlobalTheory_VeryAmpleJet_exists_rows_det_ne_zero
import Theorems.hex_e2.hex_4f.Thm_GlobalTheory_VeryAmpleJet_exists_cutting
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_0b.hex_d3.Thm_GlobalTheory_KaScale_snd_valT_comb
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_KeyKa_EtBaseChange_fst_valT_translate
import Theorems.hex_4b.hex_91.Thm_GlobalTheory_KeyKa_EtBaseChange_translate_le
import Theorems.hex_83.hex_72.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_eq
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_PointInterp_exists_separating
import Theorems.hex_70.hex_78.Thm_GlobalTheory_PointInterp_top_le_nonzeroLocus_iff
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory.VeryAmpleJet GlobalTheory.KeyKa.EtBaseChange GlobalTheory.PointInterp
namespace GlobalTheory.KeyKa
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] (x : KeyIn K) (n : ℕ), 4 ≤ n → (∀ (z : Pt x) (c : x.P.L.ι), ⊤ ≤ z.left ⁻¹ᵁ x.P.L.U c → (∃ s₀ : RR x n, valT (T := K) z.left (x.P.L.U c) (s₀.f c) ≠ 0) ∧ ∃ s : Fin x.P.g → RR x n, (∀ i, valT (T := K) z.left (x.P.L.U c) ((s i).f c) = 0) ∧ jac x s z c ≠ 0) ∧ ∀ (z z' : Pt x) (c c' : x.P.L.ι), z ≠ z' → ⊤ ≤ z.left ⁻¹ᵁ x.P.L.U c → ⊤ ≤ z'.left ⁻¹ᵁ x.P.L.U c' → ∃ s₀ : RR x n, valT (T := K) z.left (x.P.L.U c) (s₀.f c) = 0 ∧ valT (T := K) z'.left (x.P.L.U c') (s₀.f c') ≠ 0 := by
  intro hL K _ x n hn
  obtain ⟨m, s, hs⟩ := veryAmpleBy_of_veryAmpleAt x.P.isLB (hL.ample _ x.P n hn).2 (𝟙 x.P.A.left)
    (Category.id_comp _) x.P.isLB (LBIso.chartPull (h := 𝟙 _) ⟨id, fun _ _ h => h, fun _ _ _ _ _ => rfl⟩
      (chartPullPull x.P.L (𝟙 _) (𝟙 _) rfl) (PolBaseChange.lbIso_refl x.P.isLB))
  refine ⟨fun z c hc => ?_, fun z z' c c' hne hc hc' => ?_⟩
  · obtain ⟨h₀, t, ht, hcut⟩ := exists_cutting (T := DualNumber K) x.P.A.hom hs z.left (Over.w z) c hc
    refine ⟨h₀, ?_⟩
    obtain ⟨hex, htan, -⟩ := LieComb.lieComb_algebra K x.P.A x.P.g x.v x.basis.1
    choose w hw _ using hex
    obtain ⟨a, ha⟩ := exists_rows_det_ne_zero (Matrix.of fun j k => TrivSqZeroExt.snd
      (valT (T := DualNumber K) ((toUnit (epsR K) ≫ z) * x.v k).left (x.P.L.U c) ((t j).f c))) fun d hd => by
        have hz : ∀ d : Fin x.P.g → K, (Matrix.of fun j k => TrivSqZeroExt.snd
            (valT (T := DualNumber K) ((toUnit (epsR K) ≫ z) * x.v k).left (x.P.L.U c) ((t j).f c))).mulVec d = 0 →
            ∀ j, valT (T := DualNumber K) ((toUnit (epsR K) ≫ z) * w d).left (x.P.L.U c) ((t j).f c) = 0 :=
          fun d hd j => TrivSqZeroExt.ext ((fst_valT_translate z _ (htan _ _ (hw d)) hc _).trans (ht j))
            ((KaScale.snd_valT_comb x.basis.1 (hw d) z _ _).trans
              ((Finset.sum_congr rfl fun k _ => mul_comm _ _).trans (congrFun hd j)))
        have e := hcut ((toUnit (epsR K) ≫ z) * w d).left ((toUnit (epsR K) ≫ z) * w 0).left
          ((Over.w _).trans (Over.w _).symm) (fun U => translate_le z _ (htan _ _ (hw d)))
          (fun U => translate_le z _ (htan _ _ (hw 0))) (hz d hd) (hz 0 (Matrix.mulVec_zero _))
        have e' : w d = w 0 := mul_left_cancel (Over.OverMorphism.ext e)
        exact (x.basis.2 _ (htan _ _ (hw 0))).unique (e' ▸ hw d) (hw 0)
    exact ⟨fun i => t (a i), fun i => ht _, ha⟩
  · obtain ⟨σ, h₁, h₂⟩ := exists_separating x.P.A.hom (isLB_pw x.P.isLB n) hs z'.left z.left (Over.w z') (Over.w z)
      fun e => hne (Over.OverMorphism.ext e.symm)
    refine ⟨σ, (valT_eq (T := K) z.left _ hc _).trans ?_, (valT_eq (T := K) z'.left _ hc' _).trans_ne ?_⟩
    · exact not_not.1 fun h => h₂ ((top_le_nonzeroLocus_iff σ z.left c hc).2 h)
    · exact (top_le_nonzeroLocus_iff σ z'.left c' hc').1 h₁
end GlobalTheory.KeyKa

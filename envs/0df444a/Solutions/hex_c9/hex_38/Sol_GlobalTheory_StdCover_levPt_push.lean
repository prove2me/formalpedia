-- Prove2me | solution 1 for GlobalTheory.StdCover.levPt_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:44:25.938663+00:00
-- url     : https://prove2.me/submissions/3def39e7-e862-4994-ad04-e3776b7880ed

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_5e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueNaturalAlgebraMap
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_dc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AdmissibleColumnsLeAndHarmonicMapCover
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlphaFormHarmonicValueAtFramedPoint
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMul
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_ee.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueEqChartValue
import Definitions.hex_8d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullback
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_50.hex_da.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortThetaValueFieldEqMapSubfieldData
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StandardCoverShortValueEqThetaValue
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_5e.hex_70.Thm_GlobalTheory_LevelPoints_eta_nsmul
import Theorems.hex_d4.hex_a2.Thm_GlobalTheory_LevelPoints_eta_pow
import Theorems.hex_4b.hex_6a.Thm_GlobalTheory_LevelPoints_natCast_mem
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_62.hex_59.Thm_GlobalTheory_TorsionSections_eta_pow
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.StdCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Xo₂ : Moduli Dw l₂} {c₂ : Coeff l₂}
variable {n : ℕ} (d : DeltaDat Xo c n)
namespace GlobalTheory.StdCover
theorem _root_.solution (hd : d.IsLev) {S : Type} [CommRing S] {x₂ : Sp S ⟶ d.Xo₂.X} {x₀ : Sp S ⟶ Xo.X}
    (h0 : x₂ ≫ d.r = x₀) (e : (ptO d.Xo₂ x₂ ⟶ d.Xo₂.univ.t.G) →* (ptO Xo x₀ ⟶ Xo.univ.t.G))
    (he : ∀ u, (e u).left = u.left ≫ d.m.φ) {q x : Dw.La} (hq : q ∈ (d.I • ⊤ : Submodule (𝓞 E) Dw.La))
    (hx : q - (d.pd : 𝓞 E) • x ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La)) :
    levPt d.Xo₂ x₂ q ^ l.M = 1 ∧ e (levPt d.Xo₂ x₂ q) = levPt Xo x₀ x := by
  obtain ⟨-, -, hcop, hMb, -, ⟨heta, -⟩, -⟩ := hd
  have h₁ : levPt d.Xo₂ x₂ q ^ l.M = 1 := by
    rw [levPt, ← MonObj.comp_pow, ← LevelPoints.eta_nsmul, d.Xo₂.univ.eta_ker, MonObj.comp_one]
    rw [hMb, ← Nat.cast_smul_eq_nsmul (𝓞 E), Submodule.mul_smul]
    exact Submodule.smul_mem_smul (LevelPoints.natCast_mem l) hq
  have h₂ : levPt Xo x₀ x ^ l.M = 1 := by
    rw [levPt, ← MonObj.comp_pow, LevelPoints.eta_pow, MonObj.comp_one]
  have h₃ : e (levPt d.Xo₂ x₂ q) ^ d.pd = levPt Xo x₀ x ^ d.pd := by
    have a : Xo.univ.eta q = Xo.univ.eta x ^ d.pd := by
      have := Xo.univ.eta_add (q - (d.pd : 𝓞 E) • x) ((d.pd : 𝓞 E) • x)
      rwa [sub_add_cancel, Xo.univ.eta_ker _ hx, _root_.one_mul, Nat.cast_smul_eq_nsmul,
        LevelPoints.eta_nsmul] at this
    rw [← map_pow, levPt, levPt, ← MonObj.comp_pow, ← MonObj.comp_pow, ← a]
    refine Over.OverMorphism.ext ?_
    rw [he, Over.comp_left, Over.comp_left, Category.assoc, heta, Over.toUnit_left, Over.toUnit_left]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h0)
  refine ⟨h₁, ?_⟩
  have h₄ : e (levPt d.Xo₂ x₂ q) ^ l.M = levPt Xo x₀ x ^ l.M := by rw [← map_pow, h₁, map_one, h₂]
  rw [← div_eq_one, ← pow_one (_ / _), ← hcop, pow_gcd_eq_one, div_pow, div_pow, h₃, h₄, div_self', div_self']
  exact ⟨rfl, rfl⟩
end GlobalTheory.StdCover

-- Prove2me | solution 1 for GlobalTheory.CovTest.swap2_of_swapRegular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:36:37.318319+00:00
-- url     : https://prove2.me/submissions/16ba6f49-acf4-4c27-8b0f-2d019276d51b

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_25.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcFlag
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagModelOfIsIsometry
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsometryPullIdComp
import Definitions.hex_0f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLinePermuteIndex
import Definitions.hex_87.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoFlagBundleSectionStatement
import Definitions.hex_27.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarOfIntStatement
import Definitions.hex_5a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBaseChangeArithVarietyStatement
import Definitions.hex_bc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackBaseChangeStatement
import Definitions.hex_21.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBase
import Theorems.hex_58.hex_0d.Thm_GlobalTheory_CovTest_Reduce_swap_of_section
import Theorems.hex_43.hex_58.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_comp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_50.hex_ae.Thm_GlobalTheory_T_exists_regular_integral_cover_same_dimension
import Theorems.hex_16.hex_df.Thm_GlobalTheory_T_flag_bundle_base_change_arith_variety
import Theorems.hex_1d.hex_39.Thm_GlobalTheory_T_rank_two_flag_bundle_section
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory GlobalTheory.CovTest
open Limits
namespace GlobalTheory.CovTest
theorem _root_.solution : ArCalc → RegularAlteration → GdegPull →
    ∀ G : ℕ → ℤ → ℤ → MvPolynomial (Fin 3) ℝ, SwapReg G → Swap2 G := by
  intro hA hR hG G hS k _ B Y _ _ q p d hq hp π w E h H fl hfl A Φ Ψ hΦ hΨ a b
  obtain ⟨Z, _, i, hZ, hZg, hZd⟩ := GlobalTheory.T.rank_two_flag_bundle_section k B Y q p d hq hp π w E h.isVB fl hfl
  obtain ⟨B', _, ρ₀, hB', hreg, hρg, hρd⟩ := GlobalTheory.T.exists_regular_integral_cover_same_dimension hR k Z (i ≫ p) d hZ
  have hgq : IsArithVar ((ρ₀ ≫ i ≫ π) ≫ q) d := by
    rwa [Category.assoc, Category.assoc, w]
  have hgg : (ρ₀ ≫ i ≫ π) (genericPoint B') = genericPoint B := by
    rw [Scheme.Hom.comp_apply, hρg, hZg]
  have hgd : (ρ₀ ≫ i ≫ π).residueDegree (genericPoint B') ≠ 0 := by
    rw [CurveDegreesCompare.residueDegree_comp, hρg]
    exact mul_ne_zero hZd hρd
  obtain ⟨_, hY', hfg, hfd⟩ := GlobalTheory.T.flag_bundle_base_change_arith_variety k B Y B' q p d hq hp π w E h.isVB fl hfl _ hgq hgg hgd
  exact Reduce.swap_of_section hA hG hS k B Y q p d hp π w E h H fl hfl A Φ Ψ hΦ hΨ a b B' _ (ρ₀ ≫ i)
    (Category.assoc _ _ _) hgq hreg hY' hfg hfd
end GlobalTheory.CovTest

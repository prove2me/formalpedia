-- Prove2me | solution 1 for GlobalTheory.RealInhabitant.exists_real_dim_one_isFractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:05.04748+00:00
-- url     : https://prove2.me/submissions/a46ad49d-f003-47ab-9ce7-86792e47b08c

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Theorems.hex_7d.hex_21.Thm_GlobalTheory_RealInhabitant_arithBase
import Theorems.hex_95.hex_70.Thm_GlobalTheory_RealInhabitant_isUnit_three
import Theorems.hex_83.hex_90.Thm_GlobalTheory_RealInhabitant_exists_level_hypS
import Theorems.hex_80.hex_cd.Thm_GlobalTheory_ThetaReal_exists_thetaSys_real
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RealInhabitant
open TorsionGenerators NumberField
namespace GlobalTheory.RealInhabitant
theorem _root_.solution : Laws → Laws2 → ∃ (o Ω : Type) (_ : CommRing o) (_ : Field Ω) (_ : Algebra o Ω) (_ : ArithBase o Ω) (S : ThetaSys o Ω) (_ : S.Real), S.g = 1 ∧ S.Big ∧ IsFractionRing o Ω := by
  intro hL hL₂
  obtain ⟨K, _, _, R, ze, P, hR, hg, hS, ⟨lev⟩⟩ := exists_level_hypS hL 17
  have := arithBase K
  have hfr : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, x = a / b := fun x => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    exact ⟨_, R.algebraMap_mem (algebraMap (𝓞 K) _ a), _, R.algebraMap_mem (algebraMap (𝓞 K) _ b), rfl⟩
  have e : 3 ^ (17 + 1) = (3 ^ 5 * (3 ^ 2) ^ 2) ^ 2 := by norm_num
  obtain ⟨S, ρ, -, -, -, hN, hr, hSg, -⟩ := ThetaReal.exists_thetaSys_real hL hL₂ (IntThird K) K R hR hfr P 3 2 5 ze Nat.prime_three
    (by decide) le_rfl (by norm_num) (isUnit_three K) hS (e ▸ lev)
  have h1 : S.g = 1 := hSg.trans hg
  refine ⟨IntThird K, K, inferInstance, inferInstance, inferInstance, this, S, ρ, h1, ?_, inferInstance⟩
  unfold ThetaSys.Big
  rw [h1, hN, hr]
  have a : (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have b : (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2 - 1) ≤ 2 ^ (-(1 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have c : (2 : ℝ) ^ (-(1 / 4) : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  rw [Real.rpow_one] at a
  refine ⟨?_, ?_, by norm_num⟩
  · norm_num at a ⊢
    linarith
  · have d := b.trans_lt c
    generalize (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2 - 1) = u at d
    norm_num
    linarith
end GlobalTheory.RealInhabitant

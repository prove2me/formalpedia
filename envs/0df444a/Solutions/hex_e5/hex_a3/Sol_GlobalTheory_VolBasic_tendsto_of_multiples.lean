-- Prove2me | solution 1 for GlobalTheory.VolBasic.tendsto_of_multiples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:48.277143+00:00
-- url     : https://prove2.me/submissions/35161069-8453-48ac-a8d7-a87ee6fcd26b

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_33.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphismStatement
import Definitions.hex_5e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDivStatement
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_b6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsGrowthBasicPropertiesAbelianVariety
import Theorems.hex_8a.hex_c8.Thm_GlobalTheory_VolBasic_tendsto_comp_of_near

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
open GlobalTheory.ZV
open GlobalTheory GlobalTheory.VolBasic
open Filter Topology GlobalTheory.CechPic
namespace GlobalTheory.VolBasic
theorem _root_.solution (h : ℕ → ℕ) (a g c : ℕ) (ha : 1 ≤ a) (δ : ℝ)
    (hm : ∀ e e', e + c ≤ e' → h e ≤ h e')
    (hu : Tendsto (fun e : ℕ => (h (a * e) : ℝ) / (e : ℝ) ^ g) atTop (𝓝 ((a : ℝ) ^ g * δ))) :
    Tendsto (fun e : ℕ => (h e : ℝ) / (e : ℝ) ^ g) atTop (𝓝 δ) := by
  have d1 : ∀ n, a * (n / a) ≤ n := fun n => Nat.mul_div_le n a
  have d2 : ∀ n, n < a * (n / a) + a := fun n => by
    have := Nat.lt_mul_div_succ n (show 0 < a from ha)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have l := tendsto_comp_of_near (fun e => (h (a * e) : ℝ)) a g (c + a) ha δ (fun e => (e - c) / a)
    (fun e => by have := d1 (e - c); have := d2 (e - c); constructor <;> omega) hu
  have r := tendsto_comp_of_near (fun e => (h (a * e) : ℝ)) a g (c + a) ha δ (fun e => (e + c + a) / a)
    (fun e => by have := d1 (e + c + a); have := d2 (e + c + a); constructor <;> omega) hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l r ?_ ?_
  · filter_upwards [eventually_ge_atTop c] with e he
    have := d1 (e - c)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm _ _ (by omega)) (by positivity)
  · refine Eventually.of_forall fun e => ?_
    have := d2 (e + c + a)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm _ _ (by omega)) (by positivity)
end GlobalTheory.VolBasic

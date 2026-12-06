-- Prove2me | solution 1 for GlobalTheory.HTLat.latNorm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:48:22.858492+00:00
-- url     : https://prove2.me/submissions/0904418f-d2a8-4ece-9834-d13ab50cd52a

import Mathlib
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
import Definitions.hex_87.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateFreeOfCard
import Definitions.hex_37.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectivePairTOfLev
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_HtCharOfIsUnit
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_ce.hex_47.Thm_GlobalTheory_HTLat_mem_scaleLat
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] {N : ℕ}
  (v : Valuation C ℝ≥0)
namespace GlobalTheory.HTLat
theorem _root_.solution (La : Submodule O U) {c : C} (hc : c ≠ 0) (x : U) :
    latNorm v La (c • x) = v c * latNorm v La x := by
  have hpos : 0 < v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hc)
  have e : {r | ∃ a : C, c • x ∈ scaleLat a La ∧ v a = r} =
      OrderIso.mulLeft₀ (v c) hpos '' {r | ∃ a : C, x ∈ scaleLat a La ∧ v a = r} := by
    ext r
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨y, hy, h⟩ := mem_scaleLat.1 ha
      refine ⟨_, ⟨c⁻¹ * a, mem_scaleLat.2 ⟨y, hy, ?_⟩, rfl⟩, ?_⟩
      · rw [mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · change v c * v (c⁻¹ * a) = v a
        rw [← map_mul, mul_inv_cancel_left₀ hc]
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨y, hy, h⟩ := mem_scaleLat.1 ha
      exact ⟨c * a, mem_scaleLat.2 ⟨y, hy, by rw [mul_smul, h]⟩, map_mul v c a⟩
  rw [latNorm, latNorm, e]
  rcases Set.eq_empty_or_nonempty {r | ∃ a : C, x ∈ scaleLat a La ∧ v a = r} with h | h
  · rw [h, Set.image_empty, NNReal.sInf_empty, mul_zero]
  · exact (OrderIso.map_csInf' _ h (OrderBot.bddBelow _)).symm
end GlobalTheory.HTLat

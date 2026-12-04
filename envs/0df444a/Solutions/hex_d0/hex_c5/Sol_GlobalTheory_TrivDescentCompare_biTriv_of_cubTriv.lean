-- Prove2me | solution 1 for GlobalTheory.TrivDescentCompare.biTriv_of_cubTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:26.008267+00:00
-- url     : https://prove2.me/submissions/6bf71dbe-8346-413b-802e-f23edbd50d71

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_ConnectedSpaceTorus
import Definitions.hex_5b.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_WeightBundle
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_NotExistsEvenTwistSymOne
import Definitions.hex_98.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothProjOfFree
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_09.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvSurjective
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfIsWtZero
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Theorems.hex_82.hex_60.Thm_GlobalTheory_TrivDescentCompare_rep_pull
import Theorems.hex_0d.hex_f2.Thm_GlobalTheory_TrivDescentCompare_exists_gen_of_rep
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalBundleRestrictions
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TrivDescentCompare
open GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
namespace GlobalTheory.TrivDescentCompare
theorem _root_.solution {L : RigLB H} {c : CubicalStr H L} (σ : CubTriv c (𝟙 H)) : Nonempty (BiTriv c (𝟙 H)) := by
  have R : ∀ p : H ⊗ H ⟶ H, Rep L.L (pt p - pt (1 : H ⊗ H ⟶ H)) (fun Z r z J => val σ.s (r ≫ p).left z J) :=
    fun p => (rep_pull σ.gen p).congr (by
      rw [Fin.sum_univ_two]
      show (1 : ℤ) • pt (p ≫ 𝟙 H) + (-1 : ℤ) • pt (p ≫ (1 : H ⟶ H)) = _
      rw [MonObj.comp_one, Category.comp_id]
      abel) fun _ _ _ _ => rfl
  obtain ⟨a, ha, v⟩ := exists_gen_of_rep L.isLB
    (((R (fst H H * snd H H)).mul (R (fst H H)).inv).mul (R (snd H H)).inv) (lamφ (𝟙 H)) Oε (by
    rw [Fin.sum_univ_four]
    show _ = (1 : ℤ) • pt ((fst H H ≫ 𝟙 H) * snd H H) + (-1 : ℤ) • pt (fst H H ≫ 𝟙 H) + (-1 : ℤ) • pt (snd H H) +
      (1 : ℤ) • pt (1 : H ⊗ H ⟶ H)
    rw [Category.comp_id]
    abel)
  have v' : ∀ (Z : Over S) (t x : Z ⟶ H) (z : Z.left) (J), Good L.L z J → val a (lift t x).left z J =
      val σ.s (t * x).left z J * (val σ.s t.left z J)⁻¹ * (val σ.s x.left z J)⁻¹ := fun Z t x z J hJ => by
    simpa only [MonObj.comp_mul, lift_fst, lift_snd] using v Z (lift t x) z J hJ
  refine ⟨⟨a, ha, fun T t t' x z J hJ => ?_, fun T t t' x z J hJ => ?_⟩⟩
  all_goals
    have b := congrArg Additive.ofMul (σ.cub T t t' x z J hJ)
    rw [v' _ _ _ _ _ hJ, v' _ _ _ _ _ hJ, v' _ _ _ _ _ hJ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, Category.comp_id, ← _root_.mul_assoc t] at b ⊢
    linear_combination (norm := abel) b
end GlobalTheory.TrivDescentCompare

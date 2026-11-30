-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Comm.comm_of_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:32:02.722487+00:00
-- url     : https://prove2.me/submissions/5257c118-6a82-4b2e-86ba-03129b6f1a88

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_bd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraConjCocyclesCoboundariesPeriodSmul
import Definitions.hex_90.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeriodMapEquivariant
import Definitions.hex_e5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraDecompositionCocycleStatement
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Definitions.hex_5a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularForm
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorPreservesModularFormGamma1InterGamma0
import Definitions.hex_c9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGam
import Definitions.hex_e2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTCoeffFormulaCommDistinctPrimes
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
import Definitions.hex_e3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRangeMulEq
import Definitions.hex_0f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCompMul
import Definitions.hex_42.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDiamondCommuteModCoboundariesGamma1Gamma0
import Theorems.hex_72.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_Comm_cj_sub
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_CosetEval_evHom_apply
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_5f.hex_0b.Thm_GlobalTheory_HeckeFamilyMatrices_cj_mem_Z1_cj_mem_B1_per_smul
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CosetEval.evHom_apply
attribute [local simp] GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620



set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Comm
open CongruenceSubgroup
namespace GlobalTheory.HeckeFamilyMatrices.Comm
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {w : ℕ} (A B : Module.End ℂ (Γ → ℂ[X]))
    (hA : ∀ z ∈ B1 Γ w, A z ∈ B1 Γ w) (hB : ∀ z ∈ B1 Γ w, B z ∈ B1 Γ w)
    (hAc : ∀ z, cj (A z) = A (cj z)) (hBc : ∀ z, cj (B z) = B (cj z))
    (x y b : Γ → ℂ[X]) (hx : A (B x) - B (A x) ∈ B1 Γ w) (hy : A (B y) - B (A y) ∈ B1 Γ w)
    (hb : b ∈ B1 Γ w) :
    A (B (x + cj y + b)) - B (A (x + cj y + b)) ∈ B1 Γ w := by
  have hcj : ∀ z ∈ B1 Γ w, cj z ∈ B1 Γ w := (cj_mem_Z1_cj_mem_B1_per_smul Γ w).2.1
  have e : A (B (x + cj y + b)) - B (A (x + cj y + b)) =
      (A (B x) - B (A x)) + cj (A (B y) - B (A y)) + (A (B b) - B (A b)) := by
    simp only [cj_sub, hAc, hBc, map_add]
    abel
  rw [e]
  exact add_mem (add_mem hx (hcj _ hy)) (sub_mem (hA _ (hB _ hb)) (hB _ (hA _ hb)))
end GlobalTheory.HeckeFamilyMatrices.Comm

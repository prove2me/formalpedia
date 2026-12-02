-- Prove2me | solution 1 for Formalism.L2.AlgTh.ImageLatticeRepresentatives.fourth_tensor_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:49:17.027253+00:00
-- url     : https://prove2.me/submissions/ca780274-43a5-4d61-abbe-8fc7fcc747b4

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_07.hex_0b.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_asm_injective
import Theorems.hex_34.hex_53.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_representatives_fourth_power
import Theorems.hex_d6.hex_eb.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_relative_index_fourth_power
import Theorems.hex_d1.hex_15.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_hermitian_fourth_block
import Theorems.hex_42.hex_1e.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_semicharacter_fourth_power
import Theorems.hex_b6.hex_da.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_sqrt_fourth_power_inv
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_ed.hex_2b.Thm_Formalism_L2_Th1_H_interReps
import Theorems.hex_c8.hex_05.Thm_Formalism_L2_Th1_H_opUBlk4
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_9c.hex_ec.Thm_Formalism_L2_Th1_H_tens4Mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.AlgTh.ImageLatticeRepresentatives
theorem _root_.solution (h : Matrix n n ℂ) (hH : IsHerm (matH h)) (Λ₁ Λ₂ : AddSubgroup (n → ℂ)) (α : (n → ℂ) → ℂ)
    (hα : IsSemiChar (matH h) Λ₂ α) (h12 : relIdx Λ₁ Λ₂ ≠ 0) (θ : (n → ℂ) → ℂ) (hθ : θ ∈ Th (matH h) α Λ₁) :
    tens4 (inter (matH h) α Λ₁ Λ₂ θ) =
      inter (matH (blk4 h)) (fun x => ∏ a, α (slice a x)) (pow4 Λ₁) (pow4 Λ₂) (tens4 θ) := by
  classical
  obtain ⟨S, hS⟩ := (Formalism.L2.Th1.H.repsExist _ Λ₁ Λ₂ h12).1
  have hS4 := representatives_fourth_power hS
  have hH4 : IsHerm (matH (blk4 h)) := hermitian_fourth_block h hH
  have hfix4 : tens4 θ ∈ fixedBy (matH (blk4 h)) (fun x => ∏ a, α (slice a x)) (pow4 Λ₁) :=
    (Formalism.L2.Th1.H.tens4Mem n h Λ₁ α (fun _ => θ) (fun _ => hθ)).2
  funext z
  have eL : tens4 (inter (matH h) α Λ₁ Λ₂ θ) z = (((Real.sqrt (relIdx Λ₁ Λ₂) : ℝ) : ℂ)⁻¹) ^ 4 *
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => S), ∏ a, (α (p a) * opU (matH h) (p a) θ (slice a z)) := by
    simp only [tens4, Formalism.L2.Th1.H.interReps _ _ hH Λ₁ Λ₂ α hα θ hθ.2 S hS, sumU]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_univ_sum]
  have eR : inter (matH (blk4 h)) (fun x => ∏ a, α (slice a x)) (pow4 Λ₁) (pow4 Λ₂) (tens4 θ) z =
      (((Real.sqrt (relIdx Λ₁ Λ₂) : ℝ) : ℂ)⁻¹) ^ 4 *
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => S), ∏ a, (α (p a) * opU (matH h) (p a) θ (slice a z)) := by
    rw [Formalism.L2.Th1.H.interReps _ _ hH4 _ _ _ (semicharacter_fourth_power h hα) _ hfix4 _ hS4 z, relative_index_fourth_power h12, sqrt_fourth_power_inv]
    congr 1
    simp only [sumU]
    rw [Finset.sum_image (fun x _ y _ hxy => asm_injective hxy)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (Formalism.L2.Th1.H.opUBlk4 n h).2 (asm p) (fun _ => θ) z
  rw [eL, eR]
end Formalism.L2.AlgTh.ImageLatticeRepresentatives

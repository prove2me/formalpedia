-- Prove2me | solution 1 for GlobalTheory.TopPair.grid_card_weightX_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:25.193713+00:00
-- url     : https://prove2.me/submissions/e51f161b-d679-43d4-aafa-9ad48c22f6cb

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrows
import Theorems.hex_bc.hex_9b.Thm_GlobalTheory_SignedHC_GridData_entries_lam
import Theorems.hex_37.hex_0f.Thm_GlobalTheory_TopPair_grid_length_odd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.TopPair
open GlobalTheory.SignedHC Finset
variable (D : D7) (τ : D.what₂.Tau)
local notation "Γ" => grid D τ
theorem solution (j : ℕ) : ((Γ).weightX j).card ≤ D.R.k + D.R.m * sLen D + j * (D.R.t + 1) := by
  have c1 : (Γ).tops.card ≤ D.R.m + 1 := by
    unfold GridData.tops
    exact card_image_le.trans (by simp; rfl)
  have c2 : (Γ).cloudHalf.card ≤ D.R.k - 1 := by
    unfold GridData.cloudHalf
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]
    show D.R.k + 1 - 2 ≤ D.R.k - 1
    omega
  have c3 : ((Icc 1 (Γ).m).biUnion (Γ).blockC').card ≤ D.R.m * (sLen D - 1) := by
    refine card_biUnion_le.trans ?_
    simp only [GridData.blockC', card_block, sum_const, Nat.card_Icc, smul_eq_mul]
    show (D.R.m + 1 - 1) * (sLen D - 1) ≤ _
    simp
  have c4 : ((Icc 1 j).biUnion (Γ).blockMPlus).card ≤ j * (D.R.t + 1) := by
    refine card_biUnion_le.trans ?_
    simp only [GridData.blockMPlus, card_block, sum_const, Nat.card_Icc, smul_eq_mul]
    show (j + 1 - 1) * (D.R.t + 1) ≤ _
    simp
  have hs : 1 ≤ sLen D := (grid_length_odd D τ).pos
  have hk : 2 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have e : D.R.m * sLen D = D.R.m * (sLen D - 1) + D.R.m := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hs)]
  rw [GridData.weightX, GridData.entries_lam]
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _).trans ?_
  omega

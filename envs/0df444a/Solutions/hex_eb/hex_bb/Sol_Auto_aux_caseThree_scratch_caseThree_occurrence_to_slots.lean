-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_occurrence_to_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:52.356167+00:00
-- url     : https://prove2.me/submissions/c0f1c94d-e931-46aa-8f55-2868ee000ef3

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0a.hex_ec.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_neg
public import Theorems.hex_54.hex_7e.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_scaledBracketBump_neg
public import Theorems.hex_17.hex_32.Thm_Auto_aux_caseThree_scratch_caseThree_u0_threeSlot
public import Theorems.hex_23.hex_0a.Thm_Auto_aux_caseThree_scratch_caseThree_u1_kernelSlot
public import Theorems.hex_0e.hex_75.Thm_Auto_aux_caseThree_scratch_caseThreeSlotTerm_nonneg
public import Theorems.hex_5c.hex_aa.Thm_Auto_aux_caseThree_scratch_caseThree_u0_output_le_slots
public import Theorems.hex_70.hex_b6.Thm_Auto_aux_caseThree_scratch_caseThree_u1_output_le_slots
public import Theorems.hex_fe.hex_19.Thm_Auto_aux_caseThree_scratch_caseThree_u0_coefficient_nonneg
public import Theorems.hex_ee.hex_ad.Thm_Auto_aux_caseThree_scratch_caseThree_u1_coefficient_le_u0
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) :
    (∫ p : ℝ, scaledBracketBump 2 (lam j) p *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
      (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        ∑ r : Fin 3, scratch_caseThreeSlotTerm lam q j v r := by
  let S : ℝ := ∑ r : Fin 3, scratch_caseThreeSlotTerm lam q j v r
  have hlamj : 0 < lam j := (hlam j).1
  have hS : 0 ≤ S := by
    dsimp [S]
    apply Finset.sum_nonneg
    intro r _
    exact scratch_caseThreeSlotTerm_nonneg lam hlam q hq j v r
  have htwo : 0 ≤ C_twoBumpEstimate 2 2 := by
    norm_num [C_twoBumpEstimate]
  by_cases hqu : q.2 = 0
  · have hraw := scratch_caseThree_u0_threeSlot q j v (lam j) hqu (hq 0) (hq 1) hlamj
    have hslots := scratch_caseThree_u0_output_le_slots lam hlam q hq j v hqu
    have hW1first : (W (1 : Fin 2) v).1 = (v.1 + v.2) / Real.sqrt 2 := by
      simp [W]
    have hW1second : (W (1 : Fin 2) v).2 =
        -((v.1 - v.2) / Real.sqrt 2) := by
      simp [W]
      ring
    have hmain :
        (∫ p : ℝ, scaledBracketBump 2 (lam j) p *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
          (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
            (scaledBracketBump 2 (q.1 0 j) v.1 *
                scaledBracketBump 2 (max (lam j) (q.1 1 j)) v.2 +
              scaledBracketBump 2 (lam j) v.1 *
                scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
              scaledBracketBump 2 (lam j) ((v.1 + v.2) / Real.sqrt 2) *
                scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
                  ((v.1 - v.2) / Real.sqrt 2)) := by
      simpa [hW1first, hW1second,
        aux_caseTwo.ScratchCase2Fourier.scratch_scaledBracketBump_neg,
        mul_assoc] using hraw
    have hcoef := scratch_caseThree_u0_coefficient_nonneg
    calc
      (∫ p : ℝ, scaledBracketBump 2 (lam j) p *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
          (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
            (scaledBracketBump 2 (q.1 0 j) v.1 *
                scaledBracketBump 2 (max (lam j) (q.1 1 j)) v.2 +
              scaledBracketBump 2 (lam j) v.1 *
                scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
              scaledBracketBump 2 (lam j) ((v.1 + v.2) / Real.sqrt 2) *
                scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
                  ((v.1 - v.2) / Real.sqrt 2)) := hmain
      _ ≤ (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) * S :=
        mul_le_mul_of_nonneg_left hslots hcoef
  · have hqu' : q.2 = 1 := Fin.eq_one_of_ne_zero q.2 hqu
    have hraw := scratch_caseThree_u1_kernelSlot q j v (lam j) hqu' (hq 0) (hq 1) hlamj
    have hslots := scratch_caseThree_u1_output_le_slots lam hlam q hq j v hqu'
    have hprod : 0 ≤
        scaledBracketBump 2 (max (lam j) (q.1 0 j)) (W 1 v).1 *
          scaledBracketBump 2 (q.1 1 j) (W 1 v).2 := by
      exact mul_nonneg
        (aux_scaledBracketBump_nonneg 2 (lt_max_of_lt_right (hq 0 j).1) _)
        (aux_scaledBracketBump_nonneg 2 (hq 1 j).1 _)
    calc
      (∫ p : ℝ, scaledBracketBump 2 (lam j) p *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
          (2 * C_twoBumpEstimate 2 2) *
            (scaledBracketBump 2 (max (lam j) (q.1 0 j)) (W 1 v).1 *
              scaledBracketBump 2 (q.1 1 j) (W 1 v).2) := by
        simpa [mul_assoc] using hraw
      _ ≤ (2 * C_twoBumpEstimate 2 2) * S :=
        mul_le_mul_of_nonneg_left hslots (mul_nonneg (by norm_num) htwo)
      _ ≤ (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) * S :=
        mul_le_mul_of_nonneg_right scratch_caseThree_u1_coefficient_le_u0 hS
end Auto.aux_caseThree

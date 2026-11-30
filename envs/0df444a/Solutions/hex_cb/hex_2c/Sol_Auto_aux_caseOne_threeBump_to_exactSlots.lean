-- Prove2me | solution 1 for Auto.aux_caseOne_threeBump_to_exactSlots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:48.890037+00:00
-- url     : https://prove2.me/submissions/a04d2f2d-185d-4050-82cd-209a5401db2b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d4.hex_9e.Thm_Auto_aux_caseOne_threeBump_to_fourM2
public import Theorems.hex_62.hex_d7.Thm_Auto_aux_caseOne_sum_fin5
public import Theorems.hex_a4.hex_c7.Thm_Auto_aux_caseOneExactSlotTerm_nonneg
public import Theorems.hex_5b.hex_57.Thm_Auto_aux_caseOneExactSlotTerms_M2

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (lam : ℤ → ℝ)
    (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (w0 w1 : ℝ)
    (hu : q.2 = 0) (ht0lam : q.1 0 j ≤ lam j) (ht1lam : q.1 1 j ≤ lam j) :
    (∫ p : ℝ, scaledBracketBumpReal 2 (lam j) (w0 + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.1 0 j) (-w1 - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (w1 - p)) ≤
      16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          ∑ r : Fin 5,
            aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r := by
  have hraw := aux_caseOne_threeBump_to_fourM2 w0 w1 (lam j) (q.1 0 j) (q.1 1 j)
    (hlam j).1 (hq 0 j).1 (hq 1 j).1 ht0lam ht1lam
  have hterms := aux_caseOneExactSlotTerms_M2 lam q j w0 w1 hu
  have hzero : 0 ≤ aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 0 :=
    aux_caseOneExactSlotTerm_nonneg lam hlam q hq j (w0 - w1, w0 + w1) 0
  have htriangle : 0 ≤ C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) := by
    have htilde : 0 ≤ C_bumpTriangleTilde (-(1 / 2 : ℝ)) (1 / 2) := by
      unfold C_bumpTriangleTilde
      positivity
    unfold C_bumpTriangle
    exact (Real.rpow_nonneg htilde _).trans (le_max_left _ _)
  have htwo : 0 ≤ C_twoBumpEstimate (3 / 2) (3 / 2) := by
    unfold C_twoBumpEstimate
    norm_num
    positivity
  have hC : 0 ≤ 16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
      C_twoBumpEstimate (3 / 2) (3 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) htriangle) htwo
  have hsum := aux_caseOne_sum_fin5
    (fun r : Fin 5 => aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r)
  have hpad :
      aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4 ≤
        aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 0 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4 := by
    calc
      aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4 =
          0 + (aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
            aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
            aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
            aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4) := by ring
      _ ≤ aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 0 +
          (aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
            aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
            aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
            aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4) :=
          by nlinarith [hzero]
      _ = aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 0 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4 := by ring
  calc
    (∫ p : ℝ, scaledBracketBumpReal 2 (lam j) (w0 + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.1 0 j) (-w1 - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (w1 - p)) ≤
        16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2) *
            (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 0 j) (w0 - w1) *
                scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (w0 + w1) +
              scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (w0 - w1) *
                scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 1 j) (w0 + w1) +
              scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (Real.sqrt 2 * w0) *
                scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 0 j)
                  (Real.sqrt 2 * w1) +
              scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (Real.sqrt 2 * w0) *
                scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 1 j)
                  (Real.sqrt 2 * w1)) := hraw
    _ = 16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2) *
            (aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
              aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
              aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
              aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4) := by
          rw [hterms]
    _ ≤ 16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2) *
            (aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 0 +
              aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
              aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
              aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
              aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4) :=
          mul_le_mul_of_nonneg_left hpad hC
    _ = 16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2) *
            ∑ r : Fin 5,
              aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r := by
          rw [hsum]
end Auto

-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_centralLambda_hKernelShiftedScale_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:39:03.886877+00:00
-- url     : https://prove2.me/submissions/20a61415-af30-4ca5-b603-f9be191df45a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
public import Theorems.hex_a5.hex_23.Thm_Auto_aux_sequencePairDistance_succ_le_geometricDelta
public import Theorems.hex_c8.hex_06.Thm_Auto_aux_int_natAbs_le_iff
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_93.hex_be.Thm_Auto_aux_spacedSequence_monotone
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm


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
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (l : ℤ)
    (hl : l.natAbs ≤ geometricDelta γ) (e m r : Fin 2) :
    SequenceDistance (fun j => γ.scales i 1 (j + l + (e : ℤ) - 1))
      (aux_hKernelShiftedScale γ i m r) ≤
        ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by
  let d : ℕ := geometricDelta γ
  let δ : ℕ := (sequencePairDistance (γ.scales i)).untop
    (ne_of_lt (γ.finite_distance i))
  have hpair : sequencePairDistance (γ.scales i) = (δ : WithTop ℕ) := by
    exact (WithTop.coe_untop _ (ne_of_lt (γ.finite_distance i))).symm
  have hδ : δ + 1 ≤ d := by
    have h := aux_sequencePairDistance_succ_le_geometricDelta γ i
    have h' : ((δ + 1 : ℕ) : WithTop ℕ) ≤ (d : WithTop ℕ) := by
      simpa [d, hpair] using h
    exact WithTop.coe_le_coe.mp h'
  have hl' : l.natAbs ≤ d := by simpa [d] using hl
  have hlbounds : -(d : ℤ) ≤ l ∧ l ≤ d := (aux_int_natAbs_le_iff l d).mp hl'
  have hbase : WithinSequenceDistance (γ.scales i 1) (γ.scales i 0) δ := by
    apply aux_withinSequenceDistance_of_sequenceDistance_le (γ.scales_spaced i 1)
    rw [sequenceDistance_comm]
    simpa [sequencePairDistance] using hpair.le
  apply aux_sequenceDistance_le_of_within
  intro j
  fin_cases r
  · constructor
    · change γ.scales i 1 (j - ((2 * d : ℕ) : ℤ) + l + (e : ℤ) - 1) ≤
        γ.scales i 0 (j + (m : ℤ) - 1)
      calc
        γ.scales i 1 (j - ((2 * d : ℕ) : ℤ) + l + (e : ℤ) - 1) ≤
            γ.scales i 1 (j + (m : ℤ) - 1 - (δ : ℤ)) := by
          apply aux_spacedSequence_monotone (γ.scales_spaced i 1)
          omega
        _ ≤ γ.scales i 0 (j + (m : ℤ) - 1) := (hbase _).1
    · change γ.scales i 0 (j + (m : ℤ) - 1) ≤
        γ.scales i 1 (j + ((2 * d : ℕ) : ℤ) + l + (e : ℤ) - 1)
      calc
        γ.scales i 0 (j + (m : ℤ) - 1) ≤
            γ.scales i 1 (j + (m : ℤ) - 1 + (δ : ℤ)) := (hbase _).2
        _ ≤ γ.scales i 1 (j + ((2 * d : ℕ) : ℤ) + l + (e : ℤ) - 1) := by
          apply aux_spacedSequence_monotone (γ.scales_spaced i 1)
          omega
  · constructor
    · change γ.scales i 1 (j - ((2 * d : ℕ) : ℤ) + l + (e : ℤ) - 1) ≤
        γ.scales i 1 (j + (m : ℤ) - 1)
      apply aux_spacedSequence_monotone (γ.scales_spaced i 1)
      omega
    · change γ.scales i 1 (j + (m : ℤ) - 1) ≤
        γ.scales i 1 (j + ((2 * d : ℕ) : ℤ) + l + (e : ℤ) - 1)
      apply aux_spacedSequence_monotone (γ.scales_spaced i 1)
      omega
end Auto.aux_caseThree

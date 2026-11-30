-- Prove2me | solution 1 for Auto.caseOneScales_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:14.820135+00:00
-- url     : https://prove2.me/submissions/271638d8-321f-48ea-b864-e2677b6b0545

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_52.hex_9d.Thm_Auto_caseOneSlotNat_spaced
public import Theorems.hex_2b.hex_78.Thm_Auto_caseOneSlotNat_distance_bound
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_f9.hex_0e.Thm_Auto_sequenceDistance_pow_two_smul_le
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hpositive : 0 < ι.1.1)
    (b : ℕ) (m : Fin 2 → ℕ) :
    sequencePairDistance (caseOneScales γ ι i b m) ≤
      (C_gaussianDominationCombinedDistance : WithTop ℕ) *
        ((geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m : ℕ) : WithTop ℕ) := by
  let p : SequencePair := (caseOneSlotNat γ ι i b).1
  let d : ℕ := geometricDelta γ
  let h : ℕ := ι.1.1.natAbs
  have hp₀ : SpacedSequence (p 0) := by
    simpa [p] using caseOneSlotNat_spaced γ ι i b 0
  have hp₁ : SpacedSequence (p 1) := by
    simpa [p] using caseOneSlotNat_spaced γ ι i b 1
  have hbase : SequenceDistance (p 0) (p 1) ≤ ((2 * (d + h) : ℕ) : WithTop ℕ) := by
    simpa [sequencePairDistance, p, d, h] using
      caseOneSlotNat_distance_bound γ ι i hpositive b
  have hleft : SequenceDistance (fun j => (2 : ℝ) ^ (m 0) * p 0 j) (p 0) ≤
      ((m 0 : ℕ) : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    have h := sequenceDistance_pow_two_smul_le hp₀ ((m 0 : ℕ) : ℤ)
    simpa [zpow_natCast, Int.natAbs_natCast] using h
  have hright : SequenceDistance (p 1) (fun j => (2 : ℝ) ^ (m 1) * p 1 j) ≤
      ((m 1 : ℕ) : WithTop ℕ) := by
    have h := sequenceDistance_pow_two_smul_le hp₁ ((m 1 : ℕ) : ℤ)
    simpa [zpow_natCast, Int.natAbs_natCast] using h
  change SequenceDistance (fun j => (2 : ℝ) ^ (m 0) * p 0 j)
      (fun j => (2 : ℝ) ^ (m 1) * p 1 j) ≤ _
  calc
    SequenceDistance (fun j => (2 : ℝ) ^ (m 0) * p 0 j)
        (fun j => (2 : ℝ) ^ (m 1) * p 1 j) ≤
        SequenceDistance (fun j => (2 : ℝ) ^ (m 0) * p 0 j) (p 0) +
          SequenceDistance (p 0) (fun j => (2 : ℝ) ^ (m 1) * p 1 j) :=
      sequenceDistance_triangle _ _ _
    _ ≤ (m 0 : WithTop ℕ) +
          (SequenceDistance (p 0) (p 1) +
            SequenceDistance (p 1) (fun j => (2 : ℝ) ^ (m 1) * p 1 j)) := by
      gcongr
      exact sequenceDistance_triangle _ _ _
    _ ≤ (m 0 : WithTop ℕ) + ((2 * (d + h) : ℕ) : WithTop ℕ) + m 1 := by
      simpa [add_assoc] using add_le_add hbase hright
    _ ≤ (C_gaussianDominationCombinedDistance : WithTop ℕ) *
          ((d + h + aux_natPairWeight m : ℕ) : WithTop ℕ) := by
      norm_num [C_gaussianDominationCombinedDistance]
      norm_cast
      simp only [aux_natPairWeight]
      omega
end Auto

-- Prove2me | solution 1 for Auto.caseOne_distance_sqrt_q_lam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:12.847592+00:00
-- url     : https://prove2.me/submissions/a9bffcbc-62ed-412f-bd79-eaca3ca60360

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0c.hex_3e.Thm_Auto_caseOne_within_sqrt_two_smul
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_1d.hex_1f.Thm_Auto_sequenceDistance_smul
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {a q lam : ℤ → ℝ} {d h : ℕ}
    (hq : WithinSequenceDistance a q d)
    (hlam : WithinSequenceDistance a lam (d + h)) (hlam_mem : SpacedSequence lam)
    (hone : 1 ≤ h) :
    SequenceDistance (fun j => Real.sqrt 2 * q j) lam ≤
      ((2 * (d + h) : ℕ) : WithTop ℕ) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hqa : SequenceDistance q a ≤ (d : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    exact aux_sequenceDistance_le_of_within hq
  have hsqrtqa : SequenceDistance (fun j => Real.sqrt 2 * q j)
      (fun j => Real.sqrt 2 * a j) ≤ (d : WithTop ℕ) := by
    rw [sequenceDistance_smul q a hsqrt]
    exact hqa
  have halam : SequenceDistance a lam ≤ ((d + h : ℕ) : WithTop ℕ) :=
    aux_sequenceDistance_le_of_within hlam
  have hsq : SequenceDistance (fun j => Real.sqrt 2 * lam j) lam ≤ (1 : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    exact aux_sequenceDistance_le_of_within (caseOne_within_sqrt_two_smul lam hlam_mem)
  have hmiddle : SequenceDistance (fun j => Real.sqrt 2 * a j)
      (fun j => Real.sqrt 2 * lam j) ≤ ((d + h : ℕ) : WithTop ℕ) := by
    rw [sequenceDistance_smul a lam hsqrt]
    exact halam
  have htail : SequenceDistance (fun j => Real.sqrt 2 * a j)
      (fun j => Real.sqrt 2 * lam j) +
        SequenceDistance (fun j => Real.sqrt 2 * lam j) lam ≤
      ((d + h : ℕ) : WithTop ℕ) + 1 :=
    add_le_add hmiddle hsq
  calc
    SequenceDistance (fun j => Real.sqrt 2 * q j) lam ≤
        SequenceDistance (fun j => Real.sqrt 2 * q j) (fun j => Real.sqrt 2 * a j) +
          SequenceDistance (fun j => Real.sqrt 2 * a j) lam :=
      sequenceDistance_triangle _ _ _
    _ ≤ (d : WithTop ℕ) +
          (SequenceDistance (fun j => Real.sqrt 2 * a j) (fun j => Real.sqrt 2 * lam j) +
            SequenceDistance (fun j => Real.sqrt 2 * lam j) lam) := by
      gcongr
      exact sequenceDistance_triangle _ _ _
    _ ≤ (d : WithTop ℕ) + ((d + h : ℕ) : WithTop ℕ) + 1 := by
      simpa [add_assoc] using htail
    _ ≤ ((2 * (d + h) : ℕ) : WithTop ℕ) := by
      norm_cast
      omega
end Auto

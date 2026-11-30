-- Prove2me | solution 1 for Auto.aux_caseOne_m1_hminloss_of_distanceBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:08.623128+00:00
-- url     : https://prove2.me/submissions/0b238cac-d4d5-40a4-84f8-498ad7f8eb2a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_29.hex_2e.Thm_Auto_aux_caseOne_m1_distanceBall_scale_ratio_le
public import Theorems.hex_11.hex_c8.Thm_Auto_aux_caseOne_m1_min_scale_half_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hpositive : 0 < ι.1.1) (q : SequencePair × Fin 2)
    (hq₀ : SpacedSequence (q.1 0))
    (hqball : q.1 0 ∈ sequenceDistanceBall (γ.scales i 1)
      (geometricDelta γ : WithTop ℕ))
    (lambda : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) :
    ∀ p : ℝ, min 1 (lambda⁻¹ * |p|) ≤
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        Real.sqrt (1 + (q.1 0 j)⁻¹ * |p|) := by
  have hlambda_pos : 0 < lambda := by
    rw [hlambda]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have ht : 0 < q.1 0 j := (hq₀ j).1
  have hratio := aux_caseOne_m1_distanceBall_scale_ratio_le
    (γ.scales_spaced i 1) hqball ι.1.1 j
  have hpow : (2 : ℝ) ^ (-ι.1.1) =
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ)) := by
    have hnat : (ι.1.1.natAbs : ℤ) = ι.1.1 :=
      Int.natAbs_of_nonneg hpositive.le
    have hnatR : ((ι.1.1.natAbs : ℕ) : ℝ) = (ι.1.1 : ℝ) := by
      calc
        ((ι.1.1.natAbs : ℕ) : ℝ) = ((ι.1.1.natAbs : ℤ) : ℝ) := by norm_num
        _ = (ι.1.1 : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hnat
    calc
      (2 : ℝ) ^ (-ι.1.1) = Real.rpow 2 ((-ι.1.1 : ℤ) : ℝ) :=
        (Real.rpow_intCast _ _).symm
      _ = Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ)) := by
        congr 1
        rw [Int.cast_neg, ← hnatR]
  have hscale : q.1 0 j / lambda ≤
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ)) := by
    rw [hlambda]
    exact hratio.trans_eq hpow
  intro p
  convert aux_caseOne_m1_min_scale_half_le ht hlambda_pos hscale p using 1; ring_nf
end Auto

-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.continuous_ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:20:30.376179+00:00
-- url     : https://prove2.me/submissions/9dd9da77-13f6-4b7d-b4be-cd500a8eb420

import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
import Theorems.hex_f7.hex_81.Thm_PositivityTheory_KB_HeightDistance_ht_mul_le
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem continuous_dist1_mul_dist1_tp_inv :
    Continuous (fun g : Gp L N => dist1 (fun w => ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) *
      dist1 (tp g⁻¹)) := by
  unfold dist1 tp
  simp only [Matrix.transpose_apply, Pi.inv_apply]
  fun_prop
private theorem dist1_one_mul_dist1_tp_one_eq_one :
    dist1 (fun w => (((1 : Gp L N) w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) *
      dist1 (tp (1 : Gp L N)⁻¹) = 1 := by
  have h : tp (1 : Gp L N)⁻¹ = fun _ => 1 := by
    funext w
    show ((((1 : Gp L N)⁻¹ w : GL (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ)ᵀ = 1
    rw [inv_one]
    show ((1 : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᵀ = 1
    rw [Units.val_one, Matrix.transpose_one]
  rw [h]
  simp [dist1]
private theorem dist1_pos {ι : Type} [Fintype ι] (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    0 < dist1 f := by
  unfold dist1
  positivity
end PositivityTheory.KB.HeightDistance
end
end

set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution [IsTotallyComplex L] (hN : 1 ≤ N) : Continuous (ht : Gp L N → ℝ) := by
  have hEc := continuous_dist1_mul_dist1_tp_inv (L := L) (N := N)
  rw [continuous_iff_continuousAt]
  intro x
  have hg : Continuous fun y : Gp L N => x⁻¹ * y := continuous_const.mul continuous_id
  have hgi : Continuous fun y : Gp L N => (x⁻¹ * y)⁻¹ := hg.inv
  have hup : Filter.Tendsto
      (fun y : Gp L N => (dist1 (fun w => (((x⁻¹ * y) w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) *
        dist1 (tp (x⁻¹ * y)⁻¹)) * ht x) (nhds x) (nhds (ht x)) := by
    have h := ((hEc.comp hg).tendsto x).mul_const (ht x)
    simp only [Function.comp_def, inv_mul_cancel, dist1_one_mul_dist1_tp_one_eq_one, one_mul] at h
    exact h
  have hlo : Filter.Tendsto
      (fun y : Gp L N => ht x / (dist1 (fun w => (((x⁻¹ * y)⁻¹ w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) *
        dist1 (tp (x⁻¹ * y)⁻¹⁻¹))) (nhds x) (nhds (ht x)) := by
    have h := (hEc.comp hgi).tendsto x
    have hv : ((fun g : Gp L N => dist1 (fun w => ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) *
        dist1 (tp g⁻¹)) ∘ (fun y : Gp L N => (x⁻¹ * y)⁻¹)) x = 1 := by
      show dist1 (fun w => ((((x⁻¹ * x)⁻¹) w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) *
        dist1 (tp (x⁻¹ * x)⁻¹⁻¹) = 1
      rw [inv_mul_cancel, inv_one]
      exact dist1_one_mul_dist1_tp_one_eq_one
    rw [hv] at h
    have h2 := (tendsto_const_nhds (x := ht x) (f := nhds x)).div h one_ne_zero
    rw [div_one] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun y => ?_) (fun y => ?_)
  · have h := ht_mul_le hN y (x⁻¹ * y)⁻¹
    rw [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left] at h
    rw [div_le_iff₀ (mul_pos (dist1_pos _) (dist1_pos _)), mul_comm]
    simpa only [_root_.mul_inv_rev, inv_inv] using h
  · have h := ht_mul_le hN x (x⁻¹ * y)
    rw [mul_inv_cancel_left] at h
    exact h
end PositivityTheory.KB.HeightDistance

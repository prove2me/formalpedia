-- Prove2me | solution 1 for CVQKD.Discrete.bare_frame
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:24:37.61248+00:00
-- url     : https://prove2.me/submissions/ef2dc261-5c58-40e2-a28c-28e30684cf2a

import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_49.hex_f8.Thm_CVQKD_Discrete_aliceTuple_coherent
import Theorems.hex_18.hex_b0.Thm_CVQKD_Discrete_fieldPrice_formula
import Theorems.hex_6d.hex_5a.Thm_CVQKD_Discrete_scoreFactor_exp
import Theorems.hex_18.hex_93.Thm_CVQKD_Discrete_tensor_score_scalar

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {m n : ℕ}

private theorem untilted_row (L : Levels m →L[ℂ] Levels m) :
    (phasedMap 0 1 0 0 (fun _ => 0) L).comp (scoreFactor m 0 1 0 0) = L := by
  have he : levelMatrix (1 : Matrix (Fin m) (Fin m) ℂ) = ContinuousLinearMap.id ℂ _ := by
    ext x i
    simp [levelMatrix_apply, Matrix.one_apply]
  simp [phasedMap,scoreW,scoreFactor_exp,Matrix.diagonal_one,he]
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {m n : ℕ}

theorem solution (L : Levels m →L[ℂ] Levels m) (v : Space (Fin n)) :
    ∑ r : Words n m, ‖inner ℂ (aliceSample L r) v‖^2 ≤ (‖L‖^2)^n * ‖v‖^2 := by
  have he := tensor_score_scalar (n := n) (le_refl 0) zero_lt_one 0 (fun _ => 0) L
    (WithLp.ofLp (0 : Outcome n)) (fun _ => ‖L‖^2) (fun _ => sq_nonneg _)
    (fun i => by change ‖(phasedMap 0 1 0 0 _ L).comp (scoreFactor m 0 1 0 0)‖^2 ≤ _
                 rw [untilted_row]) (adjoint (aliceTuple n) v)
  simp only [samplePrice,scoreWeight,neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,
    Finset.prod_const_one,one_mul,Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    adjoint_inner_right] at he
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm
  have hm : MeasurePreserving e volume volume := complex_volume_preserving_ofLp (Fin n)
  have hc (f : (Fin n → ℂ) → ℝ≥0∞) : (∫⁻ x, f x) = ∫⁻ x, f (e x) := by
    rw [← hm.map_eq, e.measurableEmbedding.lintegral_map]
  have hw := lintegral_opticalAmplitude_norm_sq v
  rw [opticalMeasure,lintegral_smul_measure,smul_eq_mul,Fintype.card_fin] at hw
  rw [hc] at he
  have hb (x : Outcome n) : fieldPrice 0 1 0 (WithLp.ofLp (0 : Outcome n)) (e x) *
      mass (inner ℂ (aliceTuple n (tupleCoherent (e x))) v) =
      ENNReal.ofReal ((Real.pi ^ n)⁻¹) * mass (opticalAmplitude v x) := by
    change fieldPrice 0 1 0 (WithLp.ofLp (0 : Outcome n)) (WithLp.ofLp x) *
      mass (inner ℂ (aliceTuple n (tupleCoherent (WithLp.ofLp x))) v) = _
    rw [fieldPrice_formula,aliceTuple_coherent]
    simp [piWeight,ENNReal.ofReal_pow (by positivity : 0 ≤ Real.pi⁻¹),← inv_pow,opticalAmplitude]
  simp_rw [hb,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at he
  unfold mass at he
  rw [hw] at he
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (sq_nonneg _)]
  exact he

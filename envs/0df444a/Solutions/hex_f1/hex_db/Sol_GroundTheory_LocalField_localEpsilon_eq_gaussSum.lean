-- Prove2me | solution 1 for GroundTheory.LocalField.localEpsilon_eq_gaussSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:27.036676+00:00
-- url     : https://prove2.me/submissions/e3b14a1e-1aca-449c-8d61-a1f3e21bd959

import Mathlib
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Theorems.hex_22.hex_db.Thm_GroundTheory_LocalField_setIntegral_units_eq_sum
import Theorems.hex_52.hex_8f.Thm_GroundTheory_LocalField_multHaar_unitFiltrationUnits
import Theorems.hex_50.hex_4b.Thm_GroundTheory_LocalField_gaussSum_term_mul_eq
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_b6.hex_a6.Thm_GroundTheory_LocalField_haarIntegers_valBall
import Theorems.hex_45.hex_48.Thm_GroundTheory_LocalField_localEpsilon_of_not_isUnramified_eq
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_f2.hex_dc.Thm_GroundTheory_LocalField_ofReal_qrpow
import Theorems.hex_c2.hex_a0.Thm_GroundTheory_LocalField_qcpow_mul_qcpow
import Theorems.hex_ec.hex_53.Thm_GroundTheory_LocalField_quasiCharConductor_pos
import Theorems.hex_c3.hex_c7.Thm_GroundTheory_LocalField_quasiCharExt_units
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_7d.hex_b2.Thm_GroundTheory_LocalField_residueCard_ne_zero_complex
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_25.hex_10.Thm_GroundTheory_LocalField_setIntegral_ordShell_eq_haarIntegers
import Theorems.hex_79.hex_cc.Thm_GroundTheory_LocalField_setIntegral_ordShell_mul
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
variable {χ : Kˣ →* ℂˣ} {ψ : AddChar K Circle}
namespace GroundTheory.LocalField
theorem _root_.solution (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (hχ : Continuous χ)
    (hr : ¬ IsUnramifiedChar χ) (s : ℂ) :
    localEpsilon χ ψ s =
      (residueCard K : ℂ) ^ (((addCharConductor ψ - quasiCharConductor χ : ℤ) : ℂ) * s -
        (addCharConductor ψ : ℂ) / 2) * gaussSum χ ψ := by
  rw [localEpsilon_of_not_isUnramified_eq hr]
  set c := quasiCharConductor χ
  set n := addCharConductor ψ
  set m : ℤ := n - c with hm
  have hc : 1 ≤ c := quasiCharConductor_pos hχ hr
  set π := unifUnit K
  let F : Kˣ → ℂ := fun u => ((χ u : ℂˣ) : ℂ)⁻¹ * (ψ (u : K) : ℂ)

  have h1 : ∫ u in ordShell K m, F u ∂multHaar K =
      ∫ v in (unitFiltrationUnits K 0 : Set Kˣ), F (π ^ m * v) ∂multHaar K := by
    have := setIntegral_ordShell_mul F (π ^ m) 0
    rwa [ord_unifUnit_zpow, add_zero, ordShell_zero] at this

  have h2 : ∫ v in (unitFiltrationUnits K 0 : Set Kˣ), F (π ^ m * v) ∂multHaar K =
      ((multHaar K (unitFiltrationUnits K c)).toReal : ℂ) * gaussSum χ ψ := by
    exact setIntegral_units_eq_sum (fun v => F (π ^ m * v)) fun x hx w hw =>
      gaussSum_term_mul_eq hψ hψ1 hχ hr hx hw

  have h3 := setIntegral_ordShell_eq_haarIntegers (fun x => quasiCharExt χ⁻¹ x * (ψ x : ℂ)) m
  have hFe : (fun u : Kˣ => quasiCharExt χ⁻¹ (u : K) * (ψ (u : K) : ℂ)) = F := by
    funext u
    rw [quasiCharExt_units, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  simp only [hFe] at h3
  rw [h1, h2, multHaar_unitFiltrationUnits hc] at h3
  set A := ∫ x in (valBall K m : Set K) \ valBall K (m + 1), quasiCharExt χ⁻¹ x * (ψ x : ℂ)
    ∂haarIntegers K
  set C := (multHaarConst K).toReal
  have hC : (C : ℂ) ≠ 0 := by
    exact_mod_cast ENNReal.toReal_ne_zero.mpr ⟨multHaarConst_ne_zero, multHaarConst_ne_top⟩
  have hq := residueCard_ne_zero_complex (K := K)
  have hB : (haarIntegers K).real (valBall K c) = (residueCard K : ℝ) ^ (-(c : ℤ)) := by
    rw [measureReal_def, haarIntegers_valBall, ENNReal.coe_toReal, NNReal.coe_zpow,
      NNReal.coe_natCast]
  rw [hB] at h3
  push_cast at h3
  have hCq : (C : ℂ) * (residueCard K : ℂ) ^ m ≠ 0 := mul_ne_zero hC (zpow_ne_zero _ hq)
  refine mul_left_cancel₀ hCq ?_
  have e1 : (((residueCard K : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (residueCard K : ℂ) ^ (-(c : ℤ)) =
      (residueCard K : ℂ) ^ m * (residueCard K : ℂ) ^ (-(n : ℂ) / 2) := by
    rw [ofReal_qrpow, ← Complex.cpow_intCast, ← Complex.cpow_intCast, qcpow_mul_qcpow,
      qcpow_mul_qcpow]
    congr 1
    rw [hm]
    push_cast
    ring
  have e2 : (residueCard K : ℂ) ^ ((m : ℂ) * s - (n : ℂ) / 2) =
      (residueCard K : ℂ) ^ ((m : ℂ) * s) * (residueCard K : ℂ) ^ (-(n : ℂ) / 2) := by
    rw [qcpow_mul_qcpow]
    congr 1
    ring
  rw [show (((n - c : ℤ)) : ℂ) = (m : ℂ) from rfl, e2]
  linear_combination (-((residueCard K : ℂ) ^ ((m : ℂ) * s) *
    (((residueCard K : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ))) * h3 +
    ((residueCard K : ℂ) ^ ((m : ℂ) * s) * (C : ℂ) * gaussSum χ ψ) * e1
end GroundTheory.LocalField

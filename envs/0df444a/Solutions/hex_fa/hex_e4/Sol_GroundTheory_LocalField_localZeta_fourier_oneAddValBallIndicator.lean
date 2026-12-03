-- Prove2me | solution 1 for GroundTheory.LocalField.localZeta_fourier_oneAddValBallIndicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:03:16.557867+00:00
-- url     : https://prove2.me/submissions/88793ca9-a7a8-438b-9da7-7d15493d810e

import Mathlib
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
import Definitions.hex_39.hex_1d.Def_GroundTheory_LocalFields_PadicLogHom
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Theorems.hex_df.hex_d3.Thm_GroundTheory_LocalField_qcpow_zpow
import Theorems.hex_c2.hex_a0.Thm_GroundTheory_LocalField_qcpow_mul_qcpow
import Theorems.hex_81.hex_dc.Thm_GroundTheory_LocalField_isUnramifiedChar_inv_iff
import Theorems.hex_1a.hex_63.Thm_GroundTheory_LocalField_unitFiltration_sub_one_mem_valBall
import Theorems.hex_c3.hex_c7.Thm_GroundTheory_LocalField_quasiCharExt_units
import Theorems.hex_51.hex_86.Thm_GroundTheory_LocalField_oneAddValBallIndicator_mem_schwartzBruhat
import Theorems.hex_34.hex_4e.Thm_GroundTheory_LocalField_localFourier_oneAddValBallIndicator
import Theorems.hex_25.hex_10.Thm_GroundTheory_LocalField_setIntegral_ordShell_eq_haarIntegers
import Theorems.hex_57.hex_2d.Thm_GroundTheory_LocalField_localZeta_oneAddValBallIndicator
import Theorems.hex_45.hex_48.Thm_GroundTheory_LocalField_localEpsilon_of_not_isUnramified_eq
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_66.hex_21.Thm_GroundTheory_LocalField_continuous_quasiChar_inv
import Theorems.hex_fd.hex_ff.Thm_GroundTheory_LocalField_exists_apply_ne_one_of_not_isUnramified
import Theorems.hex_aa.hex_65.Thm_GroundTheory_LocalField_localFourier_mem_schwartzBruhat
import Theorems.hex_75.hex_e0.Thm_GroundTheory_LocalField_localZeta_eq_sum
import Theorems.hex_44.hex_82.Thm_GroundTheory_LocalField_measurableSet_ordShell
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_62.hex_66.Thm_GroundTheory_LocalField_mul_mem_valBall
import Theorems.hex_ec.hex_53.Thm_GroundTheory_LocalField_quasiCharConductor_pos
import Theorems.hex_02.hex_4b.Thm_GroundTheory_LocalField_quasiCharExponent_inv
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_60.hex_aa.Thm_GroundTheory_LocalField_setIntegral_ordShell_eq_zero
import Theorems.hex_bd.hex_6a.Thm_GroundTheory_LocalField_unitFiltrationUnits_antitone
import Theorems.hex_ee.hex_42.Thm_GroundTheory_LocalField_unitFiltrationUnits_quasiCharConductor_le_ker
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone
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
variable {χ : Kˣ →* ℂˣ} {ψ : AddChar K Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
  (hχ : Continuous χ)
include hψ hψ1 hχ
namespace GroundTheory.LocalField
theorem _root_.solution (hr : ¬ IsUnramifiedChar χ) {s : ℂ}
    (hs2 : s.re < 1 - quasiCharExponent χ) :
    localZeta (localFourier (selfDualMeasure ψ) ψ (oneAddValBallIndicator (quasiCharConductor χ)))
        χ⁻¹ (1 - s) =
      localEpsilon χ ψ s * localZeta (oneAddValBallIndicator (quasiCharConductor χ)) χ s := by
  set c := quasiCharConductor χ with hcdef
  set n := addCharConductor ψ with hndef
  set m : ℤ := n - c with hmdef
  set μ := selfDualMeasure ψ
  have hc : 1 ≤ c := quasiCharConductor_pos hχ hr
  have hs' : -quasiCharExponent χ⁻¹ < (1 - s).re := by
    rw [quasiCharExponent_inv, Complex.sub_re, Complex.one_re]
    linarith
  have hr' : ¬ IsUnramifiedChar χ⁻¹ := mt isUnramifiedChar_inv_iff.mp hr
  set g := localFourier μ ψ (oneAddValBallIndicator c) with hgdef
  have hg : ∀ y, g y = (ψ y : ℂ) * ((μ.real (valBall K c) : ℂ) *
      (valBall K m : Set K).indicator (fun _ => 1) y) :=
    fun y => localFourier_oneAddValBallIndicator μ hψ hψ1 c y
  have hgSB : g ∈ schwartzBruhat K :=
    localFourier_mem_schwartzBruhat μ hψ hψ1 (oneAddValBallIndicator_mem_schwartzBruhat (by omega))
  have hmn : m ≤ n := by omega
  have hM : ∀ y, g y ≠ 0 → y ∈ valBall K m := fun y hy => by
    by_contra h
    rw [hg y, Set.indicator_of_notMem (show y ∉ (valBall K m : Set K) from h)] at hy
    simp at hy
  have hN : ∀ y ∈ valBall K n, g y = g 0 := fun y hy => by
    rw [hg y, hg 0, isTrivialOn_addCharConductor hψ hψ1 y hy, AddChar.map_zero_eq_one,
      Set.indicator_of_mem (show y ∈ (valBall K m : Set K) from valBall_antitone hmn hy),
      Set.indicator_of_mem (show (0 : K) ∈ (valBall K m : Set K) from zero_mem _)]

  obtain ⟨v, hv, hv1⟩ := exists_apply_ne_one_of_not_isUnramified hχ hr
  have hvord : ord (v : K) = 0 :=
    mem_unitFiltrationUnits_zero_iff_ord.mp (unitFiltrationUnits_antitone (Nat.zero_le _) hv)
  have hvm : (v : K) - 1 ∈ valBall K ((c - 1 : ℕ) : ℤ) := unitFiltration_sub_one_mem_valBall hv
  have hvanish : ∀ k ∈ Finset.Ico m n, k ≠ m →
      (∫ u in ordShell K k, g u * (((χ⁻¹) u : ℂˣ) : ℂ) ∂multHaar K) *
        ((residueCard K : ℂ) ^ (-(1 - s))) ^ k = 0 := by
    intro k hk hkm
    have hk1 : m + 1 ≤ k := by
      have := (Finset.mem_Ico.mp hk).1
      omega
    rw [setIntegral_ordShell_eq_zero (fun u => g u * (((χ⁻¹) u : ℂˣ) : ℂ)) hvord
      (a := ((χ v : ℂˣ) : ℂ)⁻¹) (fun h => hv1 (by
        have : ((χ v : ℂˣ) : ℂ) = 1 := inv_eq_one.mp h
        exact Units.val_eq_one.mp this)) k (fun u hu => ?_), zero_mul]
    have hu0 := u.ne_zero
    have huk : ord (u : K) = k := mem_ordShell.mp hu
    have hvu : ((v * u : Kˣ) : K) - (u : K) ∈ valBall K n := by
      rw [Units.val_mul, show (v : K) * u - u = ((v : K) - 1) * u by ring]
      have := mul_mem_valBall hvm ((mem_valBall_iff_le_ord hu0).mpr le_rfl)
      refine valBall_antitone ?_ this
      rw [huk]
      omega
    have hψvu : (ψ ((v * u : Kˣ) : K) : ℂ) = (ψ (u : K) : ℂ) := by
      have := isTrivialOn_addCharConductor hψ hψ1 _ hvu
      rw [show ((v * u : Kˣ) : K) = (u : K) + (((v * u : Kˣ) : K) - u) by ring,
        AddChar.map_add_eq_mul, this, mul_one]
    have hmemu : (u : K) ∈ valBall K m := (mem_valBall_iff_le_ord hu0).mpr (by omega)
    have hmemvu : ((v * u : Kˣ) : K) ∈ valBall K m :=
      (mem_valBall_iff_le_ord (v * u).ne_zero).mpr (by rw [ord_units_mul, hvord]; omega)
    rw [hg, hg, hψvu, Set.indicator_of_mem (show ((v * u : Kˣ) : K) ∈ (valBall K m : Set K) from hmemvu),
      Set.indicator_of_mem (show (u : K) ∈ (valBall K m : Set K) from hmemu), map_mul,
      Units.val_mul, MonoidHom.inv_apply, MonoidHom.inv_apply]
    simp only [Units.val_inv_eq_inv_val]
    ring
  have hZg : localZeta g χ⁻¹ (1 - s) =
      (∫ u in ordShell K m, g u * (((χ⁻¹) u : ℂˣ) : ℂ) ∂multHaar K) *
        ((residueCard K : ℂ) ^ (-(1 - s))) ^ m := by
    rw [localZeta_eq_sum hgSB (continuous_quasiChar_inv hχ) hmn hM hN hs', if_neg hr', add_zero,
      Finset.sum_eq_single_of_mem m (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) hvanish]

  have hshell : ∫ u in ordShell K m, g u * (((χ⁻¹) u : ℂˣ) : ℂ) ∂multHaar K =
      (μ.real (valBall K c) : ℂ) *
        ∫ u in ordShell K m, quasiCharExt χ⁻¹ (u : K) * (ψ (u : K) : ℂ) ∂multHaar K := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_ordShell m) fun u hu => ?_
    have hmemu : (u : K) ∈ valBall K m :=
      (mem_valBall_iff_le_ord u.ne_zero).mpr (by rw [mem_ordShell.mp hu])
    rw [hg, Set.indicator_of_mem (show (u : K) ∈ (valBall K m : Set K) from hmemu),
      quasiCharExt_units]
    ring
  rw [hZg, hshell, setIntegral_ordShell_eq_haarIntegers (fun x => quasiCharExt χ⁻¹ x * (ψ x : ℂ)),
    localEpsilon_of_not_isUnramified_eq hr, localZeta_oneAddValBallIndicator hc
      (unitFiltrationUnits_quasiCharConductor_le_ker hχ)]
  have hμc : μ.real (valBall K c) =
      (residueCard K : ℝ) ^ ((n : ℝ) / 2) * (haarIntegers K).real (valBall K c) := by
    simp only [μ, selfDualMeasure, measureReal_def, Measure.smul_apply, ENNReal.smul_def,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_rpow, NNReal.coe_natCast]
    rfl
  rw [hμc, qcpow_zpow, ← hndef, ← hcdef, ← hmdef]
  set A := ∫ x in (valBall K m : Set K) \ valBall K (m + 1), quasiCharExt χ⁻¹ x * (ψ x : ℂ)
    ∂haarIntegers K
  set B := (haarIntegers K).real (valBall K c)
  set C := (multHaarConst K).toReal
  set r := (residueCard K : ℝ) ^ ((n : ℝ) / 2)
  have hpow : (residueCard K : ℂ) ^ m * (residueCard K : ℂ) ^ ((m : ℂ) * -(1 - s)) =
      (residueCard K : ℂ) ^ ((m : ℂ) * s) := by
    rw [← Complex.cpow_intCast, qcpow_mul_qcpow]
    congr 1
    ring
  push_cast
  linear_combination ((r : ℂ) * (B : ℂ) * (C : ℂ) * A) * hpow
end GroundTheory.LocalField

-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.isData_halfPlane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:07:29.207491+00:00
-- url     : https://prove2.me/submissions/870e0fe5-b039-4929-a2be-6adcffac5253

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_9e.hex_80.Thm_GlobalTheory_HermFrame_diagVal_formOf_eq_gnorm_sq
import Theorems.hex_46.hex_79.Thm_GlobalTheory_HermFrame_formAbsLe_iff
import Theorems.hex_63.hex_66.Thm_GlobalTheory_HermFrame_form_smul
import Theorems.hex_c8.hex_e0.Thm_GlobalTheory_HermFrame_gnorm_sq
import Theorems.hex_bf.hex_1d.Thm_GlobalTheory_HermFrame_opNorm_smul_le
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_6c.hex_1f.Thm_GlobalTheory_del_eq_of_hasFDerivAt
import Theorems.hex_14.hex_af.Thm_GlobalTheory_leviForm_re_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
namespace GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
theorem _root_.solution :
    IsData (ι := Unit) (n := Unit) 1 0 1 0 1 {z | 0 < (z ()).re} (fun _ => 1)
      (fun z => ((Real.exp (1 + (z ()).re) : ℝ) : ℂ) • 1) (fun z => Real.exp (1 + (z ()).re))
      fun _ => 1 := by
  let L : (Unit → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj ())
  have hu : ContDiff ℝ ∞ fun z : Unit → ℂ => 1 + (z ()).re := contDiff_const.add L.contDiff
  have hr : ContDiff ℝ ∞ fun z : Unit → ℂ => Real.exp (1 + (z ()).re) := hu.exp
  have ho : IsOpen {z : Unit → ℂ | 0 < (z ()).re} := isOpen_lt continuous_const L.continuous
  have h1 : (1 : Matrix Unit Unit ℂ).PosDef := PosDef.one
  have hp : ∀ z : Unit → ℂ,
      (((Real.exp (1 + (z ()).re) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)).PosDef := fun z =>
    h1.smul (by exact_mod_cast Real.exp_pos _)
  have hd : ∀ z ξ : Unit → ℂ, del (fun x : Unit → ℂ => ((1 + (x ()).re : ℝ) : ℂ)) z ξ = ξ () / 2 := by
    intro z ξ
    have : HasFDerivAt (fun x : Unit → ℂ => ((1 + (x ()).re : ℝ) : ℂ))
        (Complex.ofRealCLM.comp L) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (L.hasFDerivAt.const_add 1)
    rw [del_eq_of_hasFDerivAt this, linPart_apply]
    apply Complex.ext <;> simp [L] <;> ring
  have hl : ∀ z : Unit → ℂ, leviForm (fun x : Unit → ℂ => 1 + (x ()).re) z = 0 := by
    intro z
    have h : ContDiffAt ℂ 2 (fun x : Unit → ℂ => 1 + x ()) z :=
      contDiffAt_const.add (contDiff_apply ℂ ℂ ()).contDiffAt
    simpa using leviForm_re_eq_zero h
  have hg : ∀ ξ : Unit → ℂ, gnorm (1 : Matrix Unit Unit ℂ) ξ = ‖ξ ()‖ := by
    intro ξ
    simp [gnorm, form, dotProduct, Complex.norm_def, Complex.normSq_apply]
  refine ⟨⟨ho, fun _ _ => contDiffOn_const, fun _ _ => h1⟩, ⟨ho, fun a b => ?_, fun z _ => hp z⟩,
    hr.contDiffOn, fun z hz => Real.exp_le_exp.2 (le_add_of_nonneg_right (le_of_lt hz)),
    fun _ _ => contDiffOn_const, fun _ _ => h1.posSemidef, fun z hz v => ?_,
    fun z _ => ⟨h1, h1.posSemidef, fun ξ => ?_⟩, fun z _ => ⟨hp z, h1.posSemidef, fun ξ η => ?_⟩,
    fun z _ => ⟨h1, h1.posSemidef, fun ξ η => by simp⟩, fun z _ ξ => ?_, fun z _ => ?_⟩
  · exact ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const).contDiffOn
  · have h0 : 0 ≤ (form (1 : Matrix Unit Unit ℂ) v v).re := by
      rw [← gnorm_sq h1.posSemidef]; positivity
    have he : 1 ≤ Real.exp (1 + (z ()).re) := Real.one_le_exp (by linarith [hz.out])
    rw [form_smul, Complex.re_ofReal_mul, Real.rpow_one]
    refine ⟨mul_le_mul_of_nonneg_right ?_ h0, le_rfl⟩
    exact (Real.rpow_le_one_of_one_le_of_nonpos he (by norm_num)).trans he
  · beta_reduce
    rw [conn_smul (H := fun _ => 1) (hr.differentiable (by simp) z) (Real.exp_pos _).ne'
      (mContDiffAt_const _) (by simp)]
    simp only [Real.log_exp, hd, add_sub_cancel_left]
    refine (opNorm_smul_le h1 h1.posSemidef _ _).trans ?_
    have h2 : opNorm (1 : Matrix Unit Unit ℂ) 1 1 ≤ 1 :=
      opNorm_le_of_bound zero_le_one fun v => by rw [hg, hg]; simp [mulVec, dotProduct]
    refine (mul_le_of_le_one_right (norm_nonneg _) h2).trans ?_
    rw [hg, norm_div]; simp
  · rw [curv_smul (H := fun _ => 1) (hr.contDiffAt.of_le (by norm_cast)) (Real.exp_pos _).ne'
      (mContDiffAt_const _) (by simp)]
    simp [hl]
  · have h2 := del_ofReal_comp (t := fun x : Unit → ℂ => 1 + (x ()).re) (z := z)
      (Real.hasDerivAt_exp _) (hu.differentiable (by simp) z) ξ
    rw [hd] at h2
    have h3 : ((Real.exp (1 + (z ()).re) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have h4 : -Complex.I * (gradForm (fun x : Unit → ℂ => Real.exp (1 + (x ()).re)) z ξ ξ /
        ((Real.exp (1 + (z ()).re) : ℝ) : ℂ) ^ 2) = ((‖ξ ()‖ ^ 2 / (8 * Real.pi) : ℝ) : ℂ) := by
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [gradForm, dbar_ofReal, h2, kappa]
      generalize Real.exp (1 + (z ()).re) = x at h3
      push_cast
      rw [← Complex.mul_conj']
      simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, map_div₀, map_ofNat]
      field_simp
      rw [Complex.I_sq]; ring
    have h5 := diagVal_formOf_eq_gnorm_sq h1.posSemidef ξ
    simp only [diagVal] at h5 ⊢
    rw [h4, Complex.ofReal_re, Complex.ofReal_one, one_mul, h5, hg]
    exact div_le_self (sq_nonneg _) (by linarith [Real.pi_gt_three])
  · rw [formAbsLe_iff]
    intro ξ
    rw [diagVal_formOf_eq_gnorm_sq h1.posSemidef]
    simp [diagVal, ddc, hl, sq_nonneg]
end GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation

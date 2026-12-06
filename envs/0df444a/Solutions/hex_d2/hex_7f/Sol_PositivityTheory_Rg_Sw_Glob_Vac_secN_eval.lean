-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.Vac.secN_eval
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:57:20.879864+00:00
-- url     : https://prove2.me/submissions/a23d57a4-5e11-45f3-ba02-bf424187882d

import Definitions.hex_4c.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacA
import Definitions.hex_2d.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacD
import Theorems.hex_3c.hex_88.Thm_PositivityTheory_Rg_Sw_Glob_Vac_fac_eq
import Theorems.hex_a8.hex_d6.Thm_PositivityTheory_Rg_Sw_Glob_Vac_one_sub_neg
import Theorems.hex_b5.hex_c7.Thm_PositivityTheory_Rg_Sw_Glob_Vac_one_sub_pos
import Theorems.hex_23.hex_cb.Thm_PositivityTheory_Rg_Sw_Glob_Vac_secN_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
namespace PositivityTheory.Rg.Sw.Glob.Vac
variable {m n : ℕ}
private theorem prod_bool_fun_eq_pow_cnt_mul_pow_cnt (ε : Fin m → Bool) (F : Bool → ℂ) :
    ∏ a, F (ε a) = F true ^ cnt ε true * F false ^ cnt ε false := by
  have h : ∀ a, F (ε a) = if ε a = true then F true else F false := by
    intro a
    cases ε a <;> simp
  rw [Finset.prod_congr rfl fun a _ => h a, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  simp [cnt]
end PositivityTheory.Rg.Sw.Glob.Vac
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {m n : ℕ}
theorem solution (ε : Fin m → Bool) (c t : ℝ) (p q : ℕ) (hc : 0 < c)
    (hsign : (t = c ∧ p = cnt ε true ∧ q = cnt ε false) ∨ (t = -c ∧ p = cnt ε false ∧ q = cnt ε true))
    (b : Matrix (Fin n) (Fin n) ℂ) (hb : b.IsHermitian) :
    secN ε c t (1 : PX m n) b = ((Real.pi : ℂ) ^ n / (c : ℂ) ^ n) ^ (p + q) *
      (1 - Complex.I • b).det ^ (-(p : ℤ)) * (1 + Complex.I • b).det ^ (-(q : ℤ)) := by
  rw [secN_one ε c t hc b hb]
  rcases hsign with ⟨ht, hp, hq⟩ | ⟨ht, hp, hq⟩
  · subst hp hq
    let F : Bool → ℂ := fun β => ((Real.pi : ℂ) ^ n / (c : ℂ) ^ n) *
      ((1 - (Complex.I * ((if β = true then 1 else -1 : ℝ) : ℂ)) • b).det)⁻¹
    have hf : ∀ a, (Real.pi : ℂ) ^ n / ((c : ℂ) • 1 - (Complex.I * ((t * sR ε a : ℝ) : ℂ)) • b).det
        = F (ε a) := by
      intro a
      rw [ht, fac_eq]
      rfl
    rw [Finset.prod_congr rfl fun a _ => hf a, prod_bool_fun_eq_pow_cnt_mul_pow_cnt ε F]
    simp only [F, ↓reduceIte, Bool.false_eq_true, one_sub_pos, one_sub_neg]
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, _root_.mul_pow, _root_.mul_pow,
      _root_.inv_pow, _root_.inv_pow, pow_add]
    ring
  · subst hp hq
    let F : Bool → ℂ := fun β => ((Real.pi : ℂ) ^ n / (c : ℂ) ^ n) *
      ((1 - (Complex.I * ((if β = true then -1 else 1 : ℝ) : ℂ)) • b).det)⁻¹
    have hf : ∀ a, (Real.pi : ℂ) ^ n / ((c : ℂ) • 1 - (Complex.I * ((t * sR ε a : ℝ) : ℂ)) • b).det
        = F (ε a) := by
      intro a
      have hs : t * sR ε a = c * (if ε a = true then -1 else 1) := by
        rw [ht]
        unfold sR
        split_ifs <;> ring
      rw [hs, fac_eq]
    rw [Finset.prod_congr rfl fun a _ => hf a, prod_bool_fun_eq_pow_cnt_mul_pow_cnt ε F]
    simp only [F, ↓reduceIte, Bool.false_eq_true, one_sub_pos, one_sub_neg]
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, _root_.mul_pow, _root_.mul_pow,
      _root_.inv_pow, _root_.inv_pow, pow_add]
    ring

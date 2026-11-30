-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SignAntidiagonal.fourth_expansion_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:23:47.312804+00:00
-- url     : https://prove2.me/submissions/d9e95a51-371e-4658-a4db-96b63966a508

import Definitions.hex_58.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarInverseSimplification
import Definitions.hex_79.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourthExpansionIdentity
import Theorems.hex_8c.hex_4a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_vec_wsum
import Theorems.hex_44.hex_c6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_keyS_wI
import Theorems.hex_2c.hex_b0.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_AAv_head
import Theorems.hex_4e.hex_e2.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_derivative_leading_zb
import Theorems.hex_b6.hex_67.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_fourth_peeling_identity
import Theorems.hex_75.hex_c2.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_herm_swap
import Theorems.hex_fc.hex_82.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_keyS_inj
import Theorems.hex_4e.hex_e2.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_keyS_sR
import Theorems.hex_3b.hex_6f.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_la_congr
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_f7.hex_93.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_sgnW_sq
import Theorems.hex_52.hex_2b.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_sign_alternates_add_two
import Theorems.hex_fc.hex_c8.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_star_sgnW
import Theorems.hex_86.hex_04.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_strictMono_snoc
import Theorems.hex_6f.hex_b0.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_succAbove_val
import Theorems.hex_f0.hex_46.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_sum_lin
import Theorems.hex_7b.hex_d0.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_sum_single
import Theorems.hex_1c.hex_d7.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_third_polynomial_expansion
import Theorems.hex_0f.hex_f3.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_uniq_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val



set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
theorem _root_.solution : ExpansionDualCovector := by
  intro A _ _ M _ _ k r z' yb E La y i0 s h t ell hs hj hG hR hh ht hz' hyb hzy hya hyi0
  obtain ⟨s'', rfl⟩ : ∃ s'', s = s'' + 2 := ⟨s - 2, by omega⟩
  obtain rfl : r = i0 + s'' + 1 := by omega
  set i : Fin (i0 + s'' + 1) := ⟨i0, by omega⟩ with hidef
  set f : Fin (i0 + s'') → Fin (2 * (i0 + s'' + 1) + k + 1) :=
    fun l => sR k (i0 + s'' + 1) (i0 + s'' + 1) le_rfl (i.succAbove l) with hfdef
  have hfv : ∀ l, (f l).val = 2 * (i0 + s'' + 1) + k - (i.succAbove l).val := by intro l; simp [f, sR, esI]
  have hfk : ∀ l, keyS k _ (f l) = (i.succAbove l).val := by intro l; simp only [f]; rw [keyS_sR]
  set ew : Fin (k + 1) → Fin (i0 + s'' + 1) → Fin (2 * (i0 + s'' + 1) + k + 1) :=
    fun w => Fin.snoc (α := fun _ => Fin (2 * (i0 + s'' + 1) + k + 1)) f (wI k (i0 + s'' + 1) w) with hewdef
  have hew : ∀ w, StrictMono (fun l => keyS k _ (ew w l)) := by
    intro w
    have e : (fun l => keyS k _ (ew w l)) = Fin.snoc (α := fun _ => ℕ) (fun l => keyS k (i0 + s'' + 1) (f l)) (keyS k (i0 + s'' + 1) (wI k (i0 + s'' + 1) w)) := by
      funext l
      induction l using Fin.lastCases with
      | last => simp [ew]
      | cast l => simp [ew]
    rw [e]
    apply strictMono_snoc
    · intro a b hab; simp only [hfk]; exact Fin.strictMono_succAbove _ hab
    · intro l; rw [hfk, keyS_wI]; have := (i.succAbove l).isLt; omega
  have hew_last : ∀ w (j : Fin (i0 + s'' + 1)), ew w j = wI k _ w ↔ j = Fin.last _ := by
    intro w j
    constructor
    · intro hj
      by_contra hne
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      have := congrArg Fin.val hj
      simp only [ew, Fin.snoc_castSucc] at this
      rw [hfv] at this; simp [wI] at this; have := (i.succAbove l).isLt; omega
    · rintro rfl; simp [ew]
  have hdet : ∀ w, (Matrix.of fun a l => if a = i then (if ew w l = wI k _ w then (1 : ℂ) else 0)
      else y (Fin.castLE le_rfl a) (ew w l)).det = (-1) ^ s'' * star (h.det * t ^ s'' * sgnW s'') := by
    intro w
    rw [Matrix.det_succ_row _ i, Finset.sum_eq_single (Fin.last _)]
    · simp only [Matrix.of_apply, (hew_last w (Fin.last _)).mpr rfl, if_true, mul_one, Fin.succAbove_last]
      have hsub : (Matrix.of fun a l => if a = i then (if ew w l = wI k _ w then (1 : ℂ) else 0)
          else y (Fin.castLE le_rfl a) (ew w l)).submatrix i.succAbove Fin.castSucc =
          (starRingEnd ℂ).mapMatrix (Matrix.of fun a b : Fin (i0 + s'') => Zb i0 (s'' + 2) h t
            ((⟨i0, by omega⟩ : Fin (i0 + s'' + 1)).succAbove a).val ((⟨i0, by omega⟩ : Fin (i0 + s'' + 1)).succAbove b).val) := by
        ext a b
        simp only [Matrix.submatrix_apply, Matrix.of_apply]
        rw [if_neg (Fin.succAbove_ne i a)]
        simp only [ew, Fin.snoc_castSucc]
        have hb := (i.succAbove b).isLt
        have hbne : (i.succAbove b).val ≠ i0 := fun h' => Fin.succAbove_ne i b (Fin.ext h')
        have hane : (i.succAbove a).val ≠ i0 := fun h' => Fin.succAbove_ne i a (Fin.ext h')
        rw [hya _ _ (by simpa using hane), if_pos ⟨by rw [hfv]; omega, by rw [hfv]; omega⟩, hfv]
        rw [show 2 * (i0 + s'' + 1) + k - (2 * (i0 + s'' + 1) + k - (i.succAbove b).val) = (i.succAbove b).val by omega]
        simp [i]
      rw [hsub, ← RingHom.map_det, third_polynomial_expansion, starRingEnd_apply]
      simp only [Fin.val_last]
      rw [show i.val + (i0 + s'') = (i0 + i0) + s'' by simp [i]; ring, pow_add, ← two_mul, pow_mul]
      norm_num
    · intro j _ hj
      simp only [Matrix.of_apply, if_pos rfl]
      rw [if_neg (fun h' => hj ((hew_last w j).mp h'))]; simp
    · simp
  have harg : ell + (((i0 + s'' + 1 : ℕ)) : ℂ) - 1 = ell + ((i0 + s'' : ℕ) : ℂ) := by push_cast; ring
  have hAA : AAv k (i0 + s'' + 1) E y (i0 + s'' + 1) le_rfl ell =
      ((-1) ^ s'' * star (h.det * t ^ s'' * sgnW s'')) • ∑ w, yb (wI k _ w) •
        qminor E (ew w) (sR k _ (i0 + s'' + 1) le_rfl) (ell + ((i0 + s'' : ℕ) : ℂ)) := by
    unfold AAv
    rw [harg]
    rw [sum_lin (fun B => StrictMono (fun l => keyS k _ (B l))) (fun a p => y (Fin.castLE le_rfl a) p) i
      (fun w => yb (wI k _ w)) (fun w p => if p = wI k _ w then 1 else 0)
      (fun p => by rw [hyi0 _ (by simp [i])]; exact vec_wsum k _ yb hyb p)]
    rw [Finset.smul_sum]
    congr 1; ext w
    rw [sum_single (fun B => StrictMono (fun l => keyS k _ (B l))) (fun a p => if a = i then (if p = wI k _ w then (1 : ℂ) else 0)
      else y (Fin.castLE le_rfl a) p) (Set.range (ew w)) ?_ (ew w) (hew w) ?_, hdet w, smul_comm]
    · intro a p hp
      by_cases ha : a = i
      · rw [if_pos ha, if_neg]; intro hpw; apply hp; exact ⟨Fin.last _, by rw [hpw]; simp [ew]⟩
      · rw [if_neg ha]
        have hane : a.val ≠ i0 := fun h' => ha (Fin.ext h')
        rw [hya _ _ (by simpa using hane)]
        rw [if_neg]
        rintro ⟨hp1, hp2⟩
        apply hp
        refine ⟨Fin.castSucc ⟨if 2 * (i0 + s'' + 1) + k - p.val < i0 then 2 * (i0 + s'' + 1) + k - p.val
          else 2 * (i0 + s'' + 1) + k - p.val - 1, by split_ifs <;> omega⟩, ?_⟩
        ext; simp only [ew, Fin.snoc_castSucc]; rw [hfv, succAbove_val]; simp only [i]; split_ifs <;> omega
    · intro c hc hS; exact uniq_key (keyS k _) (keyS_inj k _) _ _ (hew w) hc hS
  have hhead : AAv k (i0 + s'' + 1) E y i0 (by omega) ell =
      star h.det • qminor E (sR k _ i0 (by omega)) (sR k _ i0 (by omega)) (ell + (i0 : ℂ) - 1) := by
    apply AAv_head
    · intro a p ha hp
      rw [hya _ _ (by omega)]
      split_ifs with hc
      · have hx : ¬ (2 * (i0 + s'' + 1) + k - p.val < i0) := by
          intro hlt; apply hp
          exact ⟨⟨2 * (i0 + s'' + 1) + k - p.val, hlt⟩, by ext; simp [sR, esI]; omega⟩
        unfold Zb; rw [dif_pos ha, dif_neg hx, star_zero]
      · rfl
    · intro a b
      have hb := b.isLt
      rw [hya _ _ (by simp; omega)]
      rw [if_pos (by simp [sR, esI]; omega)]
      have hsv : (sR k (i0 + s'' + 1) i0 (by omega) b).val = 2 * (i0 + s'' + 1) + k - b.val := by simp [sR, esI]
      have hav : (Fin.castLE (by omega : i0 ≤ i0 + s'' + 1) a).val = a.val := by simp
      unfold Zb
      rw [hav, hsv]
      rw [dif_pos a.isLt, dif_pos (by omega)]
      congr 2
      apply Fin.ext; simp only; omega
  have hP := fourth_peeling_identity A k (i0 + s'') z' yb E hG i ell hz' hyb
  have hLa : (∑ w, yb (wI k _ w) • La (qminor E (ew w) (sR k _ (i0 + s'' + 1) le_rfl) (ell + ((i0 + s'' : ℕ) : ℂ)))) =
      star t • La (qminor E (sR k _ i0 (by omega)) (sR k _ i0 (by omega)) (ell + (i0 : ℂ) - 1)) := by
    have := la_congr hR hP
    rw [map_sum] at this
    simp only [map_smul] at this
    rw [herm_swap, hzy] at this
    exact this
  have hD : Dlead i0 (s'' + 2) h t (i0 + s'' + 1 + 1) = h.det * t ^ (s'' + 2) * -sgnW s'' := by
    rw [show i0 + s'' + 1 + 1 = i0 + (s'' + 2) by omega, (derivative_leading_zb i0 (s'' + 2) h t).2, sign_alternates_add_two]
  rw [hAA, hhead, map_smul, map_smul, map_sum]
  simp only [map_smul]
  rw [hLa, hD, (derivative_leading_zb i0 (s'' + 2) h t).1, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [show s'' + 2 - 1 = s'' + 1 by omega]
  simp only [star_mul', star_pow, star_neg, star_sgnW]
  have h1 := star_ne_zero.mpr hh
  have h2 := star_ne_zero.mpr ht
  rcases mul_self_eq_one_iff.mp (sgnW_sq s'') with h3 | h3 <;> rw [h3] <;> field_simp <;> ring
end Formalism.FourierDecayAlt.P.SignAntidiagonal

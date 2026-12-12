-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.companion_matrix_gershgorin_cauchy_bridge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:08:38.056251+00:00
-- url     : https://prove2.me/submissions/32450806-6d3e-42eb-a254-69ddf85c9f9c

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_4d.hex_37.Thm_EigenvalueLocalizationRootGeometry_absInt_neg
import Theorems.hex_38.hex_b5.Thm_EigenvalueLocalizationRootGeometry_sum1_congr
import Theorems.hex_9f.hex_83.Thm_EigenvalueLocalizationRootGeometry_sum1_split_one
import Theorems.hex_d6.hex_34.Thm_EigenvalueLocalizationRootGeometry_sum1_split_two
import Theorems.hex_23.hex_ac.Thm_EigenvalueLocalizationRootGeometry_sum1_zero

open EigenvalueLocalizationRootGeometry

theorem solution (a : Nat → Int) (M : Int) (d i : Nat)
    (hi1 : 1 ≤ i) (hid : i ≤ d) (hb : ∀ k, k < d → absInt (a k) ≤ M) :
    let reach := absInt (companionMat a d i i) + deletedRowRadius (companionMat a d) d i;
    reach = (if i = 1 then absInt (a 0) else 1 + absInt (a (i - 1))) ∧
    reach ≤ 1 + M ∧
    (i = 1 → reach + 1 ≤ 1 + M) := by
  dsimp only
  have hreach : absInt (companionMat a d i i) + deletedRowRadius (companionMat a d) d i
      = (if i = 1 then absInt (a 0) else 1 + absInt (a (i - 1))) := by
    by_cases hi_eq1 : i = 1
    · subst hi_eq1
      simp only [↓reduceIte, deletedRowRadius]
      by_cases hd1 : d = 1
      · subst hd1
        have h1 : companionMat a 1 1 1 = -a 0 := by unfold companionMat; simp
        simp only [h1, sum1, ↓reduceIte, absInt_neg]
        omega
      · have hdiag : companionMat a d 1 1 = 0 := by
          unfold companionMat
          split <;> first | omega | (split <;> first | omega | rfl)
        have hsp := sum1_split_one (fun j => if j = 1 then 0 else absInt (companionMat a d 1 j)) d d (by omega) (Nat.le_refl d)
        have hlast : (if d = 1 then (0 : Int) else absInt (companionMat a d 1 d)) = absInt (a 0) := by
          have hc : companionMat a d 1 d = -a 0 := by unfold companionMat; simp
          simp only [hd1, ↓reduceIte, hc, absInt_neg]
        have hrest : sum1 (fun j => if j = d then 0 else if j = 1 then 0 else absInt (companionMat a d 1 j)) d = 0 := by
          calc sum1 (fun j => if j = d then 0 else if j = 1 then 0 else absInt (companionMat a d 1 j)) d
              = sum1 (fun _ => (0 : Int)) d := sum1_congr d (fun j hj1 hjd => by
                by_cases hjd_eq : j = d
                · simp only [hjd_eq, ↓reduceIte]
                · by_cases hj_eq1 : j = 1
                  · simp [hj_eq1]
                  · have hc : companionMat a d 1 j = 0 := by
                      unfold companionMat
                      split <;> first | omega | (split <;> first | omega | rfl)
                    simp [hjd_eq, hj_eq1, hc, absInt])
            _ = 0 := sum1_zero d
        rw [hdiag, hsp, hlast, hrest]
        simp [absInt]
    · simp only [hi_eq1, ↓reduceIte, deletedRowRadius]
      by_cases hid_eq : i = d
      · subst hid_eq
        have hdiag : absInt (companionMat a i i i) = absInt (a (i - 1)) := by
          have hc : companionMat a i i i = -a (i - 1) := by unfold companionMat; simp
          rw [hc, absInt_neg]
        have hsp := sum1_split_one (fun j => if j = i then 0 else absInt (companionMat a i i j)) (i - 1) i (by omega) (by omega)
        have hsub_term : (if i - 1 = i then (0 : Int) else absInt (companionMat a i i (i - 1))) = 1 := by
          have hne : i - 1 ≠ i := by omega
          have hc : companionMat a i i (i - 1) = 1 := by
            unfold companionMat
            split <;> first | omega | (split <;> first | rfl | omega)
          simp [hne, hc, absInt]
        have hrest : sum1 (fun j => if j = i - 1 then 0 else if j = i then 0 else absInt (companionMat a i i j)) i = 0 := by
          calc sum1 (fun j => if j = i - 1 then 0 else if j = i then 0 else absInt (companionMat a i i j)) i
              = sum1 (fun _ => (0 : Int)) i := sum1_congr i (fun j hj1 hji => by
                by_cases h1 : j = i - 1
                · simp only [h1, ↓reduceIte]
                · by_cases h2 : j = i
                  · simp [h2]
                  · have hc : companionMat a i i j = 0 := by
                      unfold companionMat
                      split <;> first | omega | (split <;> first | omega | rfl)
                    simp [h1, h2, hc, absInt])
            _ = 0 := sum1_zero i
        rw [hdiag, hsp, hsub_term, hrest]; omega
      · have hdiag : companionMat a d i i = 0 := by
          unfold companionMat
          split <;> first | omega | (split <;> first | omega | rfl)
        have hsp := sum1_split_two (fun j => if j = i then 0 else absInt (companionMat a d i j))
            (i - 1) d (by omega) d (by omega) (by omega) (by omega) (Nat.le_refl d)
        have hsub_term : (if i - 1 = i then (0 : Int) else absInt (companionMat a d i (i - 1))) = 1 := by
          have hne1 : i - 1 ≠ i := by omega
          have hc : companionMat a d i (i - 1) = 1 := by
            unfold companionMat
            split <;> first | omega | (split <;> first | rfl | omega)
          simp [hne1, hc, absInt]
        have hlast_term : (if d = i then (0 : Int) else absInt (companionMat a d i d)) = absInt (a (i - 1)) := by
          have hne : d ≠ i := by omega
          have hc : companionMat a d i d = -a (i - 1) := by unfold companionMat; simp
          simp only [hne, ↓reduceIte, hc, absInt_neg]
        have hrest : sum1 (fun j => if j = i - 1 ∨ j = d then 0 else if j = i then 0 else absInt (companionMat a d i j)) d = 0 := by
          calc sum1 (fun j => if j = i - 1 ∨ j = d then 0 else if j = i then 0 else absInt (companionMat a d i j)) d
              = sum1 (fun _ => (0 : Int)) d := sum1_congr d (fun j hj1 hjd => by
                by_cases h1 : j = i - 1 ∨ j = d
                · simp only [h1, ↓reduceIte]
                · by_cases h2 : j = i
                  · simp [h2]
                  · have hc : companionMat a d i j = 0 := by
                      unfold companionMat
                      split <;> first | omega | (split <;> first | omega | rfl)
                    simp [h1, h2, hc, absInt])
            _ = 0 := sum1_zero d
        rw [hdiag, hsp, hsub_term, hlast_term, hrest]
        simp [absInt]
  refine ⟨hreach, ?_, ?_⟩
  · rw [hreach]
    by_cases h1 : i = 1
    · simp only [h1, ↓reduceIte]
      have := hb 0 (by omega); omega
    · simp only [h1, ↓reduceIte]
      have := hb (i - 1) (by omega); omega
  · intro h1
    rw [hreach]
    simp only [h1, ↓reduceIte]
    have := hb 0 (by omega); omega

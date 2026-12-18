-- Prove2me | solution 1 for SFTvsICL.proposition_g_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:31:24.112671+00:00
-- url     : https://prove2.me/submissions/cdd34d22-5677-4bd4-89d2-e72fe95ce67e

import Mathlib

open Set

set_option maxHeartbeats 1200000 in
theorem solution (A B C : ℝ) (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (hB1 : B < 1)
    (hAC : C < A) :
    let g : ℝ → ℝ := fun x =>
      Real.sqrt ((Real.sqrt A - Real.sqrt x) ^ 2 + B * (C - x)) - (Real.sqrt A - Real.sqrt x)
    let xs : ℝ := ((Real.sqrt A - Real.sqrt (A - (1 - B) * C)) / (1 - B)) ^ 2
    xs ∈ Ioo 0 C ∧ StrictMonoOn g (Ioo 0 xs) ∧ StrictAntiOn g (Ioo xs C) ∧
      (∀ x ∈ Ioo 0 C, x ≠ xs → g x < g xs) ∧
      (∀ x ∈ Ioo 0 xs, ∃ g' : ℝ, HasDerivAt g g' x ∧ 0 < g') ∧ HasDerivAt g 0 xs ∧
      (∀ x ∈ Ioo xs C, ∃ g' : ℝ, HasDerivAt g g' x ∧ g' < 0) ∧
      g xs = B * Real.sqrt xs ∧
      B * Real.sqrt xs = B * (Real.sqrt A - Real.sqrt (A - (1 - B) * C)) / (1 - B) := by
  intro g xs
  let a := Real.sqrt A
  let k := 1-B
  let b := Real.sqrt (A-k*C)
  have ha : 0 < a := Real.sqrt_pos.mpr hA
  have ha2 : a^2 = A := Real.sq_sqrt hA.le
  have hk : 0 < k := sub_pos.mpr hB1
  have hk1 : k < 1 := by unfold k; linarith
  have ht : 0 < A-k*C := by nlinarith
  have hb : 0 < b := Real.sqrt_pos.mpr ht
  have hb2 : b^2 = A-k*C := Real.sq_sqrt ht.le
  have hba : b < a := by nlinarith
  have hr : 0 < (a-b)/k := div_pos (sub_pos.mpr hba) hk
  have hr2 : Real.sqrt xs = (a-b)/k := Real.sqrt_sq hr.le
  have hrc : (a-b)/k < Real.sqrt C := by
    rw [div_lt_iff₀ hk]
    have hac : Real.sqrt C < a := Real.sqrt_lt_sqrt hC.le hAC
    have hlt : (a-k*Real.sqrt C)^2 < b^2 := by
      have hc2 := Real.sq_sqrt hC.le
      have h1 : k*C < C := by nlinarith
      have h2 : C < a*Real.sqrt C := by nlinarith [Real.sqrt_pos.mpr hC]
      nlinarith only [mul_lt_mul_of_pos_left (show C + k*C < 2*a*Real.sqrt C by linarith) hk,
        congrArg (fun z => k^2*z) hc2,ha2,hb2]
    linarith [lt_of_pow_lt_pow_left₀ 2 hb.le hlt]
  have hs : xs ∈ Ioo 0 C := ⟨sq_pos_of_pos hr, by
    change ((a-b)/k)^2 < C
    nlinarith [Real.sq_sqrt hC.le]⟩
  let R (x : ℝ) := Real.sqrt ((a-Real.sqrt x)^2 + B*(C-x))
  let P (x : ℝ) := a-k*Real.sqrt x
  have hP (x) (hx : x ∈ Ioo 0 C) : 0 < P x := by
    have ha' : Real.sqrt x < a := Real.sqrt_lt_sqrt hx.1.le (hx.2.trans hAC)
    unfold P
    nlinarith [Real.sqrt_nonneg x]
  have hR (x) (hx : x ∈ Ioo 0 C) : 0 < R x :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hB (sub_pos.mpr hx.2)))
  have diff (x) (hx : x ∈ Ioo 0 C) : k*((R x)^2-(P x)^2) = B*((P x)^2-b^2) := by
    have h1 : (R x)^2 = _ := Real.sq_sqrt (show 0 ≤ (a-Real.sqrt x)^2+B*(C-x) from
      add_nonneg (sq_nonneg _) (mul_pos hB (sub_pos.mpr hx.2)).le)
    rw [h1,hb2,←ha2]
    unfold P k
    linear_combination (B - B^2) * (Real.sq_sqrt hx.1.le)
  have peakP : P xs = b := by
    unfold P; rw [hr2,mul_div_cancel₀ _ hk.ne'];ring
  have peakR : R xs = P xs := by
    have h := diff xs hs
    rw [peakP,sub_self,mul_zero] at h
    have h' := (mul_eq_zero.mp h).resolve_left hk.ne'
    rw [peakP];nlinarith [hR xs hs]
  let d (x : ℝ) := (R x - P x) / (2 * Real.sqrt x * R x)
  have hd (x) (hx : x ∈ Ioo 0 C) : HasDerivAt g (d x) x := by
    have hx0 := hx.1
    have h1 := (Real.hasDerivAt_sqrt hx0.ne').const_sub a
    have h2 := ((h1.pow 2).add (((hasDerivAt_id' x).const_sub C).const_mul B)).sqrt
      (ne_of_gt (show 0 < (a-Real.sqrt x)^2 + B*(C-x) from
        add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hB (sub_pos.mpr hx.2))))
    convert h2.sub h1 using 1 <;> try rfl
    have hpos := hR x hx
    unfold d P k
    unfold R at hpos ⊢
    have hxpos := Real.sqrt_pos.mpr hx0
    norm_num
    field_simp [hpos.ne', hxpos.ne']
    ring
  have up (x) (hx : x ∈ Ioo 0 xs) : 0 < d x := by
    have hx' : x ∈ Ioo 0 C := ⟨hx.1,hx.2.trans hs.2⟩
    have e : b < P x := by
      rw [←peakP];unfold P
      nlinarith [mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx.1.le hx.2) hk]
    have step := mul_pos hB (show 0 < (P x)^2-b^2 by nlinarith)
    rw [← diff x hx'] at step
    have pos := pos_of_mul_pos_right step hk.le
    exact div_pos (by nlinarith [hR x hx',hP x hx']) (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hx.1)) (hR x hx'))
  have down (x) (hx : x ∈ Ioo xs C) : d x < 0 := by
    have hx' : x ∈ Ioo 0 C := ⟨hs.1.trans hx.1,hx.2⟩
    have e : P x < b := by
      rw [←peakP];unfold P
      nlinarith [mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hs.1.le hx.1) hk]
    have step := mul_neg_of_pos_of_neg hB (show (P x)^2-b^2 < 0 by nlinarith [hP x hx'])
    rw [← diff x hx'] at step
    have neg := neg_of_mul_neg_right step hk.le
    exact div_neg_of_neg_of_pos (by nlinarith [hR x hx',hP x hx']) (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hx'.1)) (hR x hx'))
  have cont : Continuous g := by unfold g;fun_prop
  have l : StrictMonoOn g (Ioc 0 xs) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..) cont.continuousOn
    rw [interior_Ioc]
    intro x hx;rw [(hd x ⟨hx.1,hx.2.trans hs.2⟩).deriv];exact up x hx
  have r : StrictAntiOn g (Ico xs C) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico ..) cont.continuousOn
    rw [interior_Ico]
    intro x hx;rw [(hd x ⟨hs.1.trans hx.1,hx.2⟩).deriv];exact down x hx
  refine ⟨hs,l.mono Ioo_subset_Ioc_self,r.mono Ioo_subset_Ico_self,?_,?_,?_,?_,?_,?_⟩
  · intro x hx hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact l ⟨hx.1,h.le⟩ ⟨hs.1,le_rfl⟩ h
    · exact r ⟨le_rfl,hs.2⟩ ⟨h.le,hx.2⟩ h
  · exact fun x hx => ⟨_,hd x ⟨hx.1,hx.2.trans hs.2⟩,up x hx⟩
  · simpa [d,peakR] using hd xs hs
  · exact fun x hx => ⟨_,hd x ⟨hs.1.trans hx.1,hx.2⟩,down x hx⟩
  · change R xs - (a - Real.sqrt xs) = _
    rw [peakR]; unfold P k;ring
  · rw [hr2];unfold a b k;ring

-- Prove2me | solution 1 for SymNormLoad.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:12.71864+00:00
-- url     : https://prove2.me/submissions/c9c60c0f-f562-4212-932a-008acc2a0c8f

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_1e.hex_44.Def_SymNormLoad_IsLoadTransform
import Definitions.hex_49.hex_5f.Def_SymNormLoad_phi
import Definitions.hex_05.hex_89.Def_SymNormLoad_pen
import Theorems.hex_55.hex_b5.Thm_SymNormLoad_lemma_2_3
import Theorems.hex_1e.hex_b5.Thm_SymNormLoad_lemma_2_5

section
namespace SymNormLoad.Dev.Lem27

open Set

theorem phiBar_nat {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) {k : ℕ} (hk : k ≤ M) :
    phiBar Ψ (k : ℝ) = phi Ψ k := by
  unfold phiBar
  have e : max 0 (min (k : ℝ) (M : ℝ)) = k := by
    rw [min_eq_left (by exact_mod_cast hk)]
    exact max_eq_right (Nat.cast_nonneg k)
  simp only [e, Nat.floor_natCast]
  simp

theorem phi_M_pos {M : ℕ} (hM : 2 ≤ M) {Ψ : (Fin M → ℝ) → ℝ} (hΨ : IsMonotoneSymmetricNorm Ψ) :
    0 < phi Ψ M := by
  have hne : Ψ (flatVec M M) ≠ 0 := by
    intro h
    have := hΨ.eq_zero _ h
    have h2 := congrFun this ⟨0, by omega⟩
    simp [flatVec] at h2
    omega
  exact lt_of_le_of_ne (hΨ.nonneg _) (Ne.symm hne)

theorem phi_pos {M : ℕ} (hM : 2 ≤ M) {Ψ : (Fin M → ℝ) → ℝ} (hΨ : IsMonotoneSymmetricNorm Ψ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) : 0 < phi Ψ k := by
  have h23 := (lemma_2_3 M hM Ψ hΨ).2
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
  have := h23 ⟨hkpos, hkM'⟩ ⟨hMpos, le_refl _⟩ hkM'
  simp only [phiBar_nat Ψ hkM, phiBar_nat Ψ (le_refl M)] at this
  have hp := phi_M_pos hM hΨ
  have : 0 < phi Ψ k / k := lt_of_lt_of_le (by positivity) this
  exact (div_pos_iff_of_pos_right hkpos).1 this

theorem main (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h)
    (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) (L b : ℝ) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hbk : b * phi Ψ k ≤ 1) :
    pen h (L + b) - pen h L ≤ (1 / 2) * max (pen h L) ((M : ℝ) / k) := by
  have h25 := lemma_2_5 M hM Ψ hΨ h hh
  have h23 := lemma_2_3 M hM Ψ hΨ
  have hmono : MonotoneOn h (Ici 0) := h25.1.monotoneOn
  obtain ⟨h0, hd⟩ := hh
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
  have hc : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set c := Real.log (3 / 2) with hcdef
  have hphik : 0 < phi Ψ k := phi_pos hM hΨ hk1 hkM
  have hcont : ContinuousOn h (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  have hAt : ∀ t : ℝ, 0 < t → HasDerivAt h (c * phiBar Ψ ((M : ℝ) * Real.exp (-h t))) t :=
    fun t ht => (hd t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hnn : ∀ t, 0 ≤ t → 0 ≤ h t := fun t ht => by
    have := hmono (le_refl (0:ℝ) : (0:ℝ) ∈ Ici 0) ht ht; rw [h0] at this; exact this
  have hsM : ∀ t, 0 ≤ t → (M : ℝ) * Real.exp (-h t) ≤ M := fun t ht => by
    have : Real.exp (-h t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [hnn t ht]
    nlinarith
  have hspos : ∀ t, 0 < (M : ℝ) * Real.exp (-h t) := fun t => by positivity
  have hgcont : ContinuousOn (fun t => Real.exp (h t)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn hcont
  have hMk : (M : ℝ) / k ≥ 1 := by
    rw [ge_iff_le, le_div_iff₀ hkpos]; linarith
  have hphiK : phiBar Ψ (k : ℝ) = phi Ψ k := phiBar_nat Ψ hkM
  -- large penalties
  have large : ∀ t0 : ℝ, 0 ≤ t0 → (M : ℝ) / k ≤ pen h t0 →
      pen h (t0 + b) - pen h t0 ≤ pen h t0 / 2 := by
    intro t0 ht0 hlarge
    have hr : ∀ t, t0 ≤ t → (M : ℝ) * Real.exp (-h t) ≤ k := by
      intro t ht
      have h1 : h t0 ≤ h t := hmono ht0 (le_trans ht0 ht) ht
      have h2 : Real.exp (-h t) ≤ Real.exp (-h t0) := Real.exp_le_exp.2 (by linarith)
      have h3 : (M : ℝ) * Real.exp (-h t0) ≤ k := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have := (div_le_iff₀ hkpos).1 hlarge
        unfold pen at this
        linarith
      nlinarith
    have hF : MonotoneOn (fun t => c * phi Ψ k * t - h t) (Icc t0 (t0 + b)) := by
      have hsub : Icc t0 (t0 + b) ⊆ Ici 0 := fun t ht => le_trans ht0 ht.1
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact ((continuousOn_const.mul continuousOn_id).sub (hcont.mono hsub))
      · rw [interior_Icc]
        intro t ht
        have : 0 < t := lt_of_le_of_lt ht0 ht.1
        exact (((hasDerivAt_id' t).const_mul _).sub (hAt t this)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have htp : 0 < t := lt_of_le_of_lt ht0 ht.1
        have hder : HasDerivAt (fun t => c * phi Ψ k * t - h t)
            (c * phi Ψ k * 1 - c * phiBar Ψ ((M : ℝ) * Real.exp (-h t))) t :=
          ((hasDerivAt_id' t).const_mul (c * phi Ψ k)).sub (hAt t htp)
        rw [hder.deriv]
        have hle := h23.1 ⟨(hspos t).le, hsM t htp.le⟩ ⟨hkpos.le, hkM'⟩ (hr t ht.1.le)
        rw [hphiK] at hle
        simp only [mul_one]
        nlinarith
    have hdiff : h (t0 + b) - h t0 ≤ c * phi Ψ k * b := by
      have := hF ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
      simp only at this
      linarith
    have hdiff2 : h (t0 + b) - h t0 ≤ c := by
      have : c * phi Ψ k * b ≤ c := by nlinarith
      linarith
    have : Real.exp (h (t0 + b)) ≤ Real.exp (h t0) * (3 / 2) := by
      have e : Real.exp (h (t0 + b)) = Real.exp (h t0) * Real.exp (h (t0 + b) - h t0) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]
      have : Real.exp (h (t0 + b) - h t0) ≤ 3 / 2 := by
        calc _ ≤ Real.exp c := Real.exp_le_exp.2 hdiff2
          _ = 3 / 2 := Real.exp_log (by norm_num)
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    unfold pen
    linarith
  by_cases hcase : (M : ℝ) / k ≤ pen h L
  · have := large L hL hcase
    have : pen h L / 2 ≤ (1 / 2) * max (pen h L) ((M : ℝ) / k) := by
      have := le_max_left (pen h L) ((M : ℝ) / k)
      linarith
    linarith
  · push_neg at hcase
    -- find t1 with g t1 ≥ M/k
    have hex : ∃ t1, L ≤ t1 ∧ (M : ℝ) / k ≤ pen h t1 := by
      by_contra hno
      push_neg at hno
      set B := Real.log ((M : ℝ) / k) with hB
      have hB0 : 0 ≤ B := Real.log_nonneg hMk
      set a := c * phi Ψ k with ha
      have hapos : 0 < a := mul_pos hc hphik
      have hr : ∀ t, L ≤ t → (k : ℝ) ≤ (M : ℝ) * Real.exp (-h t) := by
        intro t ht
        have h1 := hno t ht
        unfold pen at h1
        have h2 : Real.exp (h t) * k < M := by
          have := (lt_div_iff₀ hkpos).1 h1
          linarith
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        linarith
      have hF : MonotoneOn (fun t => h t - a * t) (Ici L) := by
        have hsub : Ici L ⊆ Ici 0 := fun t ht => le_trans hL ht
        apply monotoneOn_of_deriv_nonneg (convex_Ici L)
        · exact ((hcont.mono hsub).sub (continuousOn_const.mul continuousOn_id))
        · rw [interior_Ici]
          intro t ht
          have : 0 < t := lt_of_le_of_lt hL ht
          exact ((hAt t this).sub ((hasDerivAt_id' t).const_mul _)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]
          intro t ht
          have htp : 0 < t := lt_of_le_of_lt hL ht
          have hder : HasDerivAt (fun t => h t - a * t)
            (c * phiBar Ψ ((M : ℝ) * Real.exp (-h t)) - a * 1) t :=
          (hAt t htp).sub ((hasDerivAt_id' t).const_mul a)
          rw [hder.deriv]
          have hle := h23.1 ⟨hkpos.le, hkM'⟩ ⟨(hspos t).le, hsM t htp.le⟩ (hr t ht.le)
          rw [hphiK] at hle
          simp only [mul_one]
          nlinarith
      set t := L + (B + 1) / a with ht
      have htL : L ≤ t := by
        have : 0 ≤ (B + 1) / a := by positivity
        linarith
      have h1 := hF (le_refl L : L ∈ Ici L) htL htL
      simp only at h1
      have h2 : h L ≥ 0 := hnn L hL
      have h3 : a * ((B + 1) / a) = B + 1 := by field_simp
      have h4 : h t ≥ B + 1 := by nlinarith
      have h5 := hno t htL
      unfold pen at h5
      have := Real.log_le_log (by positivity) h5.le
      rw [Real.log_exp] at this
      linarith
    obtain ⟨t1, hLt1, hgt1⟩ := hex
    have hcontI : ContinuousOn (fun t => pen h t) (Icc L t1) :=
      hgcont.mono (fun t ht => le_trans hL ht.1)
    obtain ⟨tk, htk, hgtk⟩ := intermediate_value_Icc hLt1 hcontI ⟨hcase.le, hgt1⟩
    have htkL : L ≤ tk := htk.1
    have hlarge := large tk (le_trans hL htkL) (by simp only at hgtk; rw [hgtk])
    simp only at hgtk
    have hinc := h25.2.2.2 b hb (show L ∈ Ici 0 from hL) (show tk ∈ Ici 0 from le_trans hL htkL) htkL
    simp only at hinc
    unfold pen at *
    have := le_max_right (Real.exp (h L)) ((M : ℝ) / k)
    rw [hgtk] at hlarge
    linarith

end SymNormLoad.Dev.Lem27

namespace SymNormLoad

theorem chk_lemma_2_7 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h)
    (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) (L b : ℝ) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hbk : b * phi Ψ k ≤ 1) :
    pen h (L + b) - pen h L ≤ (1 / 2) * max (pen h L) ((M : ℝ) / k) :=
  Dev.Lem27.main M hM Ψ hΨ h hh k hk1 hkM L b hL hb hbk

end SymNormLoad

end

theorem solution : type_of% @SymNormLoad.chk_lemma_2_7 := @SymNormLoad.chk_lemma_2_7

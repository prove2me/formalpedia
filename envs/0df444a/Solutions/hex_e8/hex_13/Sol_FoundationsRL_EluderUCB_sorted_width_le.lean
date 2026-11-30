-- Prove2me | solution 1 for FoundationsRL.EluderUCB.sorted_width_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:17:32.887822+00:00
-- url     : https://prove2.me/submissions/beea64be-098f-4d9e-b984-0c70e5dce21c

import Mathlib
import Definitions.hex_6a.hex_1c.Def_FoundationsRL_EluderUCB_edim
import Definitions.hex_29.hex_dd.Def_FoundationsRL_EluderUCB_width
import Theorems.hex_25.hex_06.Thm_FoundationsRL_EluderUCB_sorted_width_count

open scoped ENNReal
open FoundationsRL.EluderUCB

theorem width_le_one_SWl {Act : Type*} (F : Set (Act → ℝ))
    (hF : ∀ f ∈ F, ∀ p, f p ∈ Set.Icc (0 : ℝ) 1) (fstar : Act → ℝ) (hfstar : fstar ∈ F)
    (β : ℝ) (π : ℕ → Act) (t : ℕ) (p : Act) : width F fstar β π t p ≤ 1 := by
  unfold width
  refine iSup₂_le fun f hf => ?_
  have h1 := (hF f hf.1 p).2
  have h2 := (hF fstar hfstar p).1
  exact_mod_cast (show f p - fstar p ≤ 1 by linarith)

theorem edimRaw_le_edim_SWl {Act : Type*} (F : Set (Act → ℝ)) (fstar : Act → ℝ)
    (hfstar : fstar ∈ F) (ε α : ℝ) (h : ε ≤ α) : edimRaw F fstar α ≤ edim F ε := by
  have h1 : edimRaw F fstar α ≤ edimFstar F fstar ε := by
    unfold edimFstar
    exact le_sup_of_le_left (le_iSup₂_of_le α h le_rfl)
  exact h1.trans (by unfold edim; exact le_iSup₂_of_le fstar hfstar le_rfl)

theorem solution {Act : Type*} (F : Set (Act → ℝ))
    (hF : ∀ f ∈ F, ∀ p, f p ∈ Set.Icc (0 : ℝ) 1) (fstar : Act → ℝ) (hfstar : fstar ∈ F)
    (β : ℝ) (hβ : 1 ≤ β) (T : ℕ) (π : ℕ → Act)
    (i : ℕ → ℕ) (hi : Set.BijOn i (Finset.Icc 1 T) (Finset.Icc 1 T))
    (hmono : ∀ τ ∈ Finset.Icc 1 T, ∀ τ' ∈ Finset.Icc 1 T, τ ≤ τ' →
      width F fstar (4 * β) π (i τ') (π (i τ')) ≤ width F fstar (4 * β) π (i τ) (π (i τ)))
    (τ : ℕ) (hτ : τ ∈ Finset.Icc 1 T) (ε : ℝ) (hε : 0 < ε)
    (hw : (ε : EReal) < width F fstar (4 * β) π (i τ) (π (i τ))) :
    ENNReal.ofReal (width F fstar (4 * β) π (i τ) (π (i τ))).toReal ≤
      (ENNReal.ofReal (5 * β) * (edim F ε : ℝ≥0∞) / (τ : ℝ≥0∞)) ^ (1 / 2 : ℝ) := by
  set w := width F fstar (4 * β) π (i τ) (π (i τ)) with hwdef
  have hw1 : w ≤ 1 := width_le_one_SWl F hF fstar hfstar (4 * β) π (i τ) (π (i τ))
  have hwtop : w ≠ ⊤ := ne_top_of_le_ne_top (by exact_mod_cast EReal.coe_ne_top 1) hw1
  have hwbot : w ≠ ⊥ := ne_bot_of_gt hw
  set W := w.toReal with hWdef
  have hWw : (W : EReal) = w := EReal.coe_toReal hwtop hwbot
  have hεW : ε < W := by rw [← hWw] at hw; exact_mod_cast hw
  have hτ1 : 1 ≤ τ := (Finset.mem_Icc.1 hτ).1
  have hτpos : (0 : ℝ) < τ := by exact_mod_cast hτ1
  rcases eq_or_ne (edim F ε) ⊤ with hE | hE
  · have h5 : ENNReal.ofReal (5 * β) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero]; linarith
    rw [hE]
    simp only [ENat.toENNReal_top]
    rw [ENNReal.mul_top h5, ENNReal.top_div_of_ne_top (by simp),
      ENNReal.top_rpow_of_pos (by norm_num)]
    exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hE
  set s := Real.sqrt (5 * β * n / τ) with hs
  have key : W ≤ s := by
    by_contra hcon
    push Not at hcon
    set α := (max ε s + W) / 2 with hαdef
    have hmax : max ε s < W := max_lt hεW hcon
    have hαgt : max ε s < α := by rw [hαdef]; linarith
    have hαW : α < W := by rw [hαdef]; linarith
    have hεα : ε < α := lt_of_le_of_lt (le_max_left _ _) hαgt
    have hsα : s < α := lt_of_le_of_lt (le_max_right _ _) hαgt
    have hα0 : 0 < α := hε.trans hεα
    have hαw : (α : EReal) < w := by rw [← hWw]; exact_mod_cast hαW
    obtain ⟨h1, h2, h3⟩ := sorted_width_count F hF fstar hfstar β hβ T π i hi hmono τ hτ α hα0 hαw
    have hE' : (edimRaw F fstar α : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
      have := edimRaw_le_edim_SWl F fstar hfstar ε α hεα.le
      rw [← hn] at this
      exact_mod_cast this
    have hchain : (τ : ℝ≥0∞) ≤ ENNReal.ofReal (5 * β / α ^ 2) * (n : ℝ≥0∞) :=
      ((h1.trans h2).trans h3).trans (by gcongr)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
    have hα2 : 0 < α ^ 2 := by positivity
    have h4 : α ^ 2 ≤ 5 * β * n / τ := by
      rw [le_div_iff₀ hτpos]
      have : (τ : ℝ) * α ^ 2 ≤ 5 * β / α ^ 2 * n * α ^ 2 := mul_le_mul_of_nonneg_right hchain hα2.le
      calc α ^ 2 * τ = τ * α ^ 2 := by ring
        _ ≤ 5 * β / α ^ 2 * n * α ^ 2 := this
        _ = 5 * β * n := by field_simp
    have hs0 : 0 ≤ 5 * β * n / τ := by positivity
    have hss : s ^ 2 = 5 * β * n / τ := Real.sq_sqrt hs0
    have hsnn : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  rw [← hn]
  simp only [ENat.toENNReal_coe]
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast τ, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_div_of_pos hτpos, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal key

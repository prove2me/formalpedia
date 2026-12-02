-- Prove2me | solution 1 for SymNormLoad.corollary_2_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:13.000817+00:00
-- url     : https://prove2.me/submissions/126cec9e-f844-458a-87c9-9c3d6a17fd24

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_1e.hex_44.Def_SymNormLoad_IsLoadTransform
import Definitions.hex_cb.hex_e1.Def_SymNormLoad_Phi__cbe170
import Definitions.hex_49.hex_5f.Def_SymNormLoad_phi
import Definitions.hex_8d.hex_b6.Def_SymNormLoad_kthLargest
import Theorems.hex_0a.hex_2b.Thm_SymNormLoad_lemma_2_2
import Theorems.hex_1e.hex_b5.Thm_SymNormLoad_lemma_2_5
import Theorems.hex_e8.hex_a7.Thm_SymNormLoad_lemma_2_7

section
namespace SymNormLoad.Dev.Cor28

open Finset

theorem harm_sum (M : ℕ) :
    ∑ j : Fin M, (M : ℝ) / ((M - (j : ℕ) : ℕ) : ℝ) = M * (harmonic M : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (M : ℝ) / ((M - j : ℕ) : ℝ)) M]
  rw [← Finset.sum_range_reflect]
  rw [harmonic, Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.1 hi
  have : M - (M - 1 - i) = i + 1 := by omega
  rw [this]
  push_cast
  ring

theorem main (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h)
    (L z : Fin M → ℝ) (hL : 0 ≤ L) (hz : 0 ≤ z) (hΨz : Ψ z ≤ 1) :
    Phi h (L + z) - Phi h L ≤
      (1 / 2) * Phi h L + ((M : ℝ) / 2) * ((harmonic M : ℝ) - 1) := by
  have h25 := lemma_2_5 M hM Ψ hΨ h hh
  have h22 := (lemma_2_2 M hM Ψ hΨ z hz).1
  set σ := Tuple.sort z with hσ
  have hge : ∀ t, 0 ≤ t → 1 ≤ pen h t := by
    intro t ht
    have := h25.1.monotoneOn (le_refl (0:ℝ) : (0:ℝ) ∈ Set.Ici 0) ht ht
    rw [hh.1] at this
    unfold pen
    exact Real.one_le_exp this
  have key : ∀ j : Fin M,
      pen h (L (σ j) + z (σ j)) - pen h (L (σ j)) ≤
        (1 / 2) * (pen h (L (σ j)) + (M : ℝ) / ((M - (j : ℕ) : ℕ) : ℝ) - 1) := by
    intro j
    have hj := j.2
    have hk1 : 1 ≤ M - (j : ℕ) := by omega
    have hkM : M - (j : ℕ) ≤ M := by omega
    have hzk : kthLargest z (M - (j : ℕ)) = z (σ j) := by
      unfold kthLargest
      rw [dif_pos ⟨hk1, hkM⟩]
      congr 2
      ext
      simp only
      omega
    have hb : z (σ j) * phi Ψ (M - (j : ℕ)) ≤ 1 := by
      have := h22 (M - (j : ℕ)) hk1 hkM
      rw [hzk] at this
      linarith
    have h27 := lemma_2_7 M hM Ψ hΨ h hh (M - (j : ℕ)) hk1 hkM (L (σ j)) (z (σ j))
      (hL (σ j)) (hz (σ j)) hb
    have hg1 := hge _ (hL (σ j))
    have hMk : (1 : ℝ) ≤ (M : ℝ) / ((M - (j : ℕ) : ℕ) : ℝ) := by
      have hkpos : (0 : ℝ) < ((M - (j : ℕ) : ℕ) : ℝ) := by exact_mod_cast hk1
      rw [le_div_iff₀ hkpos]
      have : ((M - (j : ℕ) : ℕ) : ℝ) ≤ M := by exact_mod_cast hkM
      linarith
    have hmax : max (pen h (L (σ j))) ((M : ℝ) / ((M - (j : ℕ) : ℕ) : ℝ)) ≤
        pen h (L (σ j)) + (M : ℝ) / ((M - (j : ℕ) : ℕ) : ℝ) - 1 := by
      apply max_le <;> linarith
    linarith
  have e1 : Phi h (L + z) - Phi h L =
      ∑ j : Fin M, (pen h (L (σ j) + z (σ j)) - pen h (L (σ j))) := by
    unfold Phi
    rw [← Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp σ]
    simp [Pi.add_apply]
  have e2 : ∑ j : Fin M, pen h (L (σ j)) = Phi h L := by
    unfold Phi
    exact Equiv.sum_comp σ (fun i => pen h (L i))
  rw [e1]
  calc _ ≤ ∑ j : Fin M, (1 / 2) * (pen h (L (σ j)) + (M : ℝ) / ((M - (j : ℕ) : ℕ) : ℝ) - 1) :=
        Finset.sum_le_sum (fun j _ => key j)
    _ = (1 / 2) * (∑ j : Fin M, pen h (L (σ j)) + ∑ j : Fin M, (M : ℝ) / ((M - (j : ℕ) : ℕ) : ℝ)
          - M) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp
    _ = _ := by
        rw [e2, harm_sum]
        ring

end SymNormLoad.Dev.Cor28

namespace SymNormLoad

theorem chk_corollary_2_8 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h)
    (L z : Fin M → ℝ) (hL : 0 ≤ L) (hz : 0 ≤ z) (hΨz : Ψ z ≤ 1) :
    Phi h (L + z) - Phi h L ≤
      (1 / 2) * Phi h L + ((M : ℝ) / 2) * ((harmonic M : ℝ) - 1) :=
  Dev.Cor28.main M hM Ψ hΨ h hh L z hL hz hΨz

end SymNormLoad

end

theorem solution : type_of% @SymNormLoad.chk_corollary_2_8 := @SymNormLoad.chk_corollary_2_8

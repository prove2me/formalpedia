-- Prove2me | solution 1 for WildeQIT.EntManip.lemma_19_4_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:27:58.957286+00:00
-- url     : https://prove2.me/submissions/0ea03e1b-cfd5-4a48-9aba-282b36396586

import Mathlib
import Definitions.hex_7c.hex_ad.Def_WildeQIT_classicalTraceDist

theorem solution (k l : ℕ) (hl : 0 < l) (hlk : l ≤ k) :
    ∃ g : Fin k → Fin l × Fin ⌈(k : ℝ) / l⌉₊, Function.Injective g ∧
      (1 / 2 : ℝ) * WildeQIT.classicalTraceDist
        (fun _ => (1 / (l : ℝ)) * (1 / (⌈(k : ℝ) / l⌉₊ : ℝ)))
        (fun z => ∑ w ∈ Finset.univ.filter (fun w => g w = z), (1 / (k : ℝ)))
        ≤ (l : ℝ) / k := by
  classical
  set c := ⌈(k : ℝ) / l⌉₊ with hc
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hkR : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le hl hlk
  have hc1 : (k : ℝ) / l ≤ c := Nat.le_ceil _
  have hc2 : (c : ℝ) < (k : ℝ) / l + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkc : (k : ℝ) ≤ l * c := by rw [div_le_iff₀ hlR] at hc1; linarith
  have hlc : (l : ℝ) * c < k + l := by
    have h3 : (c : ℝ) - 1 < k / l := by linarith
    rw [lt_div_iff₀ hlR] at h3
    linarith
  have hkcN : k ≤ c * l := by
    have : (k : ℝ) ≤ c * l := by linarith
    exact_mod_cast this
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hkcN; simp at hkcN; omega
    · exact h0
  let g : Fin k → Fin l × Fin c := fun w =>
    (⟨w.val % l, Nat.mod_lt _ hl⟩,
     ⟨w.val / l, (Nat.div_lt_iff_lt_mul hl).mpr (lt_of_lt_of_le w.isLt hkcN)⟩)
  have hginj : Function.Injective g := by
    intro w1 w2 h
    have h1 : w1.val % l = w2.val % l := congrArg (fun z => (z.1 : ℕ)) h
    have h2 : w1.val / l = w2.val / l := congrArg (fun z => (z.2 : ℕ)) h
    apply Fin.ext
    rw [← Nat.div_add_mod w1.val l, ← Nat.div_add_mod w2.val l, h1, h2]
  refine ⟨g, hginj, ?_⟩
  set img := (Finset.univ : Finset (Fin k)).image g with himg
  have hcard_img : img.card = k := by
    rw [himg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hq : ∀ z, (∑ w ∈ Finset.univ.filter (fun w => g w = z), (1 / (k : ℝ))) =
      if z ∈ img then 1 / (k : ℝ) else 0 := by
    intro z
    split_ifs with hz
    · obtain ⟨w0, -, rfl⟩ := Finset.mem_image.mp hz
      have : Finset.univ.filter (fun w => g w = g w0) = {w0} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hginj h, fun h => h ▸ rfl⟩
      rw [this, Finset.sum_singleton]
    · apply Finset.sum_eq_zero
      intro w hw
      exact absurd (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩) hz
  unfold WildeQIT.classicalTraceDist
  simp_rw [hq]
  set p : ℝ := 1 / (l : ℝ) * (1 / (c : ℝ)) with hp
  have hcR : (0 : ℝ) < c := by exact_mod_cast hcpos
  have hp_le : p ≤ 1 / (k : ℝ) := by
    rw [hp, div_mul_div_comm, one_mul, one_div_le_one_div (by positivity) hkR]
    exact hkc
  have hsplit : (∑ z : Fin l × Fin c, |p - if z ∈ img then 1 / (k : ℝ) else 0|)
      = ∑ z ∈ img, (1 / (k : ℝ) - p) + ∑ z ∈ imgᶜ, p := by
    rw [← Finset.sum_add_sum_compl img]
    congr 1
    · apply Finset.sum_congr rfl; intro z hz; rw [if_pos hz, abs_sub_comm, abs_of_nonneg (by linarith)]
    · apply Finset.sum_congr rfl; intro z hz
      rw [if_neg (Finset.mem_compl.mp hz), sub_zero, abs_of_nonneg (by positivity)]
  rw [hsplit, Finset.sum_const, Finset.sum_const, Finset.card_compl, hcard_img, nsmul_eq_mul, nsmul_eq_mul]
  have hcardU : Fintype.card (Fin l × Fin c) = l * c := by simp
  rw [hcardU, Nat.cast_sub (by exact_mod_cast hkc), Nat.cast_mul]
  rw [hp]
  rw [div_eq_mul_inv (l : ℝ) k]
  field_simp
  have a1 : (k : ℝ) * (l * c - k) ≤ k * l := mul_le_mul_of_nonneg_left (by linarith) hkR.le
  have a2 : (k : ℝ) * l ≤ l * c * l := mul_le_mul_of_nonneg_right hkc hlR.le
  nlinarith

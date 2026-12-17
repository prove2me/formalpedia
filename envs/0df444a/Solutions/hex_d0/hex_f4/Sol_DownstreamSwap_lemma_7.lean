-- Prove2me | solution 1 for DownstreamSwap.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:12:46.028519+00:00
-- url     : https://prove2.me/submissions/5d68643e-bc5e-413b-8dfe-8516000515dc

import Definitions.hex_1e.hex_f6.Def_DownstreamSwap_Calibration
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
open DownstreamSwap Finset
theorem solution (d T : ℕ) (C : Set (Fin d → ℝ)) (hconv : Convex ℝ C) (hcomp : IsCompact C)
    (hcube : C ⊆ cube d) (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ))
    (hπ : ∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) :
    1 / (d : ℝ) * (ece π / T) ^ 2 ≤ k2 π / T ∧ k2 π / T ≤ ece π / T := by
  classical
  let e (p : Fin T × Fin d) := |(π p.1).1 p.2 - recal π (π p.1).1 p.2|
  have hsum : ∑ p, e p = ece π := by rw [Fintype.sum_prod_type]; rfl
  have hsq : ∑ p, e p ^ 2 = k2 π := by simp [Fintype.sum_prod_type, e, k2]
  have hcs : ece π ^ 2 ≤ (T : ℝ) * d * k2 π := by
    simpa [hsum, hsq] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := e))
  constructor
  · rcases Nat.eq_zero_or_pos T with rfl|ht
    · simp
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · simp [k2]
    have ht' : 0 < (T : ℝ) := by exact_mod_cast ht
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hcs) ht'.le]
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
    rw [← hsum, ← hsq]
    apply sum_le_sum
    intro ⟨t,i⟩ _
    let s := univ.filter (fun j => (π j).1 = (π t).1)
    have hn : 0 < (s.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ : 0 < s.card)
    have hr : recal π (π t).1 i = (∑ j ∈ s, (π j).2 i) / s.card := by
      simp [recal, predCount, s, Finset.sum_apply, div_eq_inv_mul]
    have hlo : 0 ≤ ∑ j ∈ s, (π j).2 i := sum_nonneg fun j _ => (hcube (hπ j).2 i).1
    have hhi : (∑ j ∈ s, (π j).2 i) ≤ (s.card : ℝ) := by
      simpa using (sum_le_sum (s := s) (g := fun _ => (1:ℝ)) fun j _ => (hcube (hπ j).2 i).2)
    have hr0 : 0 ≤ recal π (π t).1 i := hr ▸ div_nonneg hlo hn.le
    have hr1 : recal π (π t).1 i ≤ 1 := hr ▸ (div_le_one hn).mpr hhi
    have hle : e (t,i) ≤ 1 := abs_le.mpr ⟨by linarith [(hcube (hπ t).1 i).1], by linarith [(hcube (hπ t).1 i).2]⟩
    simpa [sq] using mul_le_mul_of_nonneg_left hle (abs_nonneg _)

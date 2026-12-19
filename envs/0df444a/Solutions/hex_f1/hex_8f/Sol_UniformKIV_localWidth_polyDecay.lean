-- Prove2me | solution 1 for UniformKIV.localWidth_polyDecay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:27:58.557386+00:00
-- url     : https://prove2.me/submissions/43ab04d6-9558-48d9-a48c-1005b68a6f36

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model

open scoped InnerProductSpace
open UniformKIV

namespace UniformKIV.LW

/-- Integral comparison: `Σ_{m < s < N} s^{-p} ≤ m^{1-p}/(p-1)`. -/
theorem tail_sum_le (p : ℝ) (hp : 1 < p) (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∑ s ∈ Finset.range N, (if m < s then (s : ℝ) ^ (-p) else 0) ≤ (m : ℝ) ^ (1 - p) / (p - 1) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hb0 : 0 ≤ (m : ℝ) ^ (1 - p) / (p - 1) :=
    div_nonneg (Real.rpow_nonneg hm0.le _) (by linarith)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfil : (Finset.range N).filter (fun s => m < s) = Finset.Ico (m + 1) N := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfil]
  rcases lt_or_ge N (m + 1) with hN | hN
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; exact hb0
  have hsub : ∑ s ∈ Finset.Ico (m + 1) N, (s : ℝ) ^ (-p) ≤
      ∑ s ∈ Finset.Ico (m + 1) (N + 1), (s : ℝ) ^ (-p) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
      (fun s _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hshift : ∑ s ∈ Finset.Ico (m + 1) (N + 1), (s : ℝ) ^ (-p) =
      ∑ i ∈ Finset.Ico m N, (fun x : ℝ => x ^ (-p)) ((i + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_Ico_add' (fun s : ℕ => (s : ℝ) ^ (-p)) m N 1]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Icc (m : ℝ) (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hint := AntitoneOn.sum_le_integral_Ico (by omega : m ≤ N) hanti
  have hN' : (m : ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
  have hz : (0 : ℝ) ∉ Set.uIcc (m : ℝ) (N : ℝ) := by
    rw [Set.uIcc_of_le hN']; intro h; linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by linarith, hz⟩)] at hint
  have hN0 : 0 ≤ (N : ℝ) ^ (-p + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have e : ((N : ℝ) ^ (-p + 1) - (m : ℝ) ^ (-p + 1)) / (-p + 1) ≤ (m : ℝ) ^ (1 - p) / (p - 1) := by
    rw [show -p + 1 = 1 - p by ring, show 1 - p = -(p - 1) by ring, div_neg, ← neg_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (-(p - 1))]
  linarith

end UniformKIV.LW

open UniformKIV.LW in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (ρ ω cl cu : ℝ) (hA : PolyDecay A ρ ω cl cu) (hρ : ρ < 2)
    (m : ℕ) (hm : 1 ≤ m) :
    localWidthSq A m ≤ cu * ω * ((ρ - 1) / (2 - ρ)) * (m : ℝ) ^ (1 - 1 / (ρ - 1)) ∧
    localWidth A m ≤
      Real.sqrt (cu * ω * ((ρ - 1) / (2 - ρ))) * (m : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * ρ - 2)) := by
  obtain ⟨hρ1, -, hω, hcl, hclu, hev⟩ := hA
  set p := 1 / (ρ - 1) with hpdef
  have hρ1' : 0 < ρ - 1 := by linarith
  have hp : 1 < p := by rw [hpdef, lt_div_iff₀ hρ1']; linarith
  have hcu : 0 < cu := lt_of_lt_of_le hcl hclu
  have hcoef : (ρ - 1) / (2 - ρ) = 1 / (p - 1) := by
    rw [hpdef]; field_simp; ring
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : localWidthSq A m ≤ cu * ω * ((ρ - 1) / (2 - ρ)) * (m : ℝ) ^ (1 - 1 / (ρ - 1)) := by
    unfold localWidthSq
    apply Real.tsum_le_of_sum_range_le
    · intro s
      split_ifs with h
      · have h1 : 1 ≤ s := by omega
        have := (hev s h1).1
        have : 0 < cl * ω * (s : ℝ) ^ (-1 / (ρ - 1)) :=
          mul_pos (mul_pos hcl hω) (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < s)) _)
        linarith
      · exact le_rfl
    · intro N
      have hle : ∑ s ∈ Finset.range N, (if m < s then eigenvalue A s else 0) ≤
          ∑ s ∈ Finset.range N, cu * ω * (if m < s then (s : ℝ) ^ (-p) else 0) := by
        apply Finset.sum_le_sum; intro s _
        split_ifs with h
        · have h1 : 1 ≤ s := by omega
          have := (hev s h1).2
          rw [show -p = -1 / (ρ - 1) by rw [hpdef]; ring]; exact this
        · simp
      rw [← Finset.mul_sum] at hle
      have ht := tail_sum_le p hp m hm N
      calc _ ≤ _ := hle
        _ ≤ cu * ω * ((m : ℝ) ^ (1 - p) / (p - 1)) :=
          mul_le_mul_of_nonneg_left ht (mul_pos hcu hω).le
        _ = _ := by rw [hcoef]; ring
  refine ⟨hsq, ?_⟩
  unfold localWidth
  have hc0 : 0 ≤ cu * ω * ((ρ - 1) / (2 - ρ)) :=
    mul_nonneg (mul_pos hcu hω).le (div_nonneg hρ1'.le (by linarith))
  calc Real.sqrt (localWidthSq A m)
      ≤ Real.sqrt (cu * ω * ((ρ - 1) / (2 - ρ)) * (m : ℝ) ^ (1 - 1 / (ρ - 1))) :=
        Real.sqrt_le_sqrt hsq
    _ = _ := by
      rw [Real.sqrt_mul hc0, Real.sqrt_eq_rpow ((m : ℝ) ^ (1 - 1 / (ρ - 1))),
        ← Real.rpow_mul hm0.le]
      congr 2
      field_simp

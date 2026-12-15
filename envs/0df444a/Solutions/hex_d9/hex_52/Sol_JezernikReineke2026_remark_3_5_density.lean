-- Prove2me | solution 1 for JezernikReineke2026.remark_3_5_density
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:47:02.705971+00:00
-- url     : https://prove2.me/submissions/3e35bb7a-c8cd-4c34-92e8-5400263a72c6

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

open JezernikReineke2026
open Module Filter Topology

lemma fract_ne_zero_aux (k : ℕ) (hk : 2 ≤ k) (h : ℕ) (hh : 1 ≤ h) :
    Int.fract (epsOpt k * h) ≠ 0 := by
  intro hf
  rw [Int.fract_eq_iff] at hf
  obtain ⟨-, -, z, hz⟩ := hf
  simp only [sub_zero] at hz
  set s : ℕ := (k - 1) ^ 2 + 4 with hs
  have hsR : ((s : ℕ) : ℝ) = (k : ℝ) ^ 2 - 2 * k + 5 := by
    rw [hs]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hnsq : ¬ IsSquare s := by
    rintro ⟨m, hm⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hs
    rcases Nat.lt_or_ge m (j + 1) with h1 | h1
    · have : m * m ≤ j * j := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · subst h2; ring_nf at hm; omega
      · have : (j + 2) * (j + 2) ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
  have hirr : Irrational (Real.sqrt s) := irrational_sqrt_natCast_iff.mpr hnsq
  apply hirr
  refine ⟨(k + 1 - 2 * z / h : ℚ), ?_⟩
  have hh' : (h : ℝ) ≠ 0 := by positivity
  unfold epsOpt at hz
  rw [← hsR] at hz
  push_cast
  field_simp
  linarith
-- gap lemma
lemma gap_aux (α c : ℝ) (d1 d2 : ℕ) (hlt : d1 < d2)
    (hc1 : c ≤ Int.fract (α * ((d2 - d1 : ℕ) : ℝ)))
    (hc2 : c ≤ 1 - Int.fract (α * ((d2 - d1 : ℕ) : ℝ)))
    (h1 : Int.fract (α * d1) < c) (h2 : Int.fract (α * d2) < c) : False := by
  have hcast : ((d2 - d1 : ℕ) : ℝ) = (d2 : ℝ) - d1 := by
    rw [Nat.cast_sub hlt.le]
  rw [hcast] at hc1 hc2
  have f1 := Int.fract_nonneg (α * d1)
  have f2 := Int.fract_nonneg (α * d2)
  set m : ℤ := ⌊α * d2⌋ - ⌊α * d1⌋ - ⌊α * ((d2 : ℝ) - d1)⌋ with hm
  have hmR : (m : ℝ) = Int.fract (α * ((d2 : ℝ) - d1)) - Int.fract (α * d2) +
      Int.fract (α * d1) := by
    rw [hm]; push_cast; simp only [Int.fract]; ring
  have p : (0 : ℝ) < m := by rw [hmR]; linarith
  have q : (m : ℝ) < 1 := by rw [hmR]; linarith
  have p' : 0 < m := by exact_mod_cast p
  have q' : m < 1 := by exact_mod_cast q
  omega

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun d : ℕ =>
          Int.fract (epsOpt k * d) < 1 / Real.sqrt d)).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  set α := epsOpt k
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨H, hH⟩ := exists_nat_gt (2 / ε)
  have hHpos : (0 : ℝ) < H := lt_trans (by positivity) hH
  have hH1 : 1 ≤ H := by exact_mod_cast hHpos
  let g : ℕ → ℝ := fun h => min (Int.fract (α * h)) (1 - Int.fract (α * h))
  obtain ⟨h0, h0mem, h0min⟩ := (Finset.Icc 1 H).exists_min_image g
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hH1⟩⟩
  set c := g h0 with hcdef
  have hcpos : 0 < c := by
    have hne := fract_ne_zero_aux k hk h0 (Finset.mem_Icc.mp h0mem).1
    have h1 := Int.fract_nonneg (α * h0)
    have h2 := Int.fract_lt_one (α * h0)
    simp only [hcdef, g, lt_min_iff]
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), by linarith⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c ^ 2)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  -- for d ≥ M, 1/√d < c
  have hsmall : ∀ d : ℕ, M ≤ d → 1 / Real.sqrt d < c := by
    intro d hd
    have hdR : (M : ℝ) ≤ d := by exact_mod_cast hd
    have hdpos : (0 : ℝ) < d := lt_of_lt_of_le hMpos hdR
    have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    rw [div_lt_iff₀ hsq]
    have : 1 / c < Real.sqrt d := by
      rw [show 1 / c = Real.sqrt ((1 / c) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_lt_sqrt (by positivity)
      calc (1 / c) ^ 2 = 1 / c ^ 2 := by rw [div_pow, one_pow]
        _ < (M : ℝ) := hM
        _ ≤ (d : ℝ) := hdR
    rw [div_lt_iff₀ hcpos] at this
    linarith
  set P : ℕ → Prop := fun d => Int.fract (α * d) < 1 / Real.sqrt d
  have key : ∀ d1 d2 : ℕ, M ≤ d1 → d1 < d2 → d2 - d1 ≤ H → P d1 → P d2 → False := by
    intro d1 d2 hd1 hlt hle p1 p2
    have hmem : d2 - d1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨by omega, hle⟩
    have hmin := h0min _ hmem
    simp only [g] at hmin
    exact gap_aux α c d1 d2 hlt (le_trans hmin (min_le_left _ _))
      (le_trans hmin (min_le_right _ _)) (lt_trans p1 (hsmall d1 hd1))
      (lt_trans p2 (hsmall d2 (by omega)))
  have hcard : ∀ N : ℕ, ((Finset.Icc 1 N).filter P).card ≤ M + (N / H + 1) := by
    intro N
    set S := (Finset.Icc 1 N).filter P
    rw [← Finset.card_filter_add_card_filter_not (fun d => d < M)]
    apply add_le_add
    · calc (S.filter (fun d => d < M)).card ≤ (Finset.range M).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter] at hx
            exact Finset.mem_range.mpr hx.2
        _ = M := Finset.card_range M
    · calc (S.filter (fun d => ¬ d < M)).card ≤ (Finset.range (N / H + 1)).card := by
            apply Finset.card_le_card_of_injOn (fun d => d / H)
            · intro x hx
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hx
              simp only [Finset.coe_range, Set.mem_Iio]
              have := Nat.div_le_div_right (c := H) hx.1.1.2
              omega
            · intro x hx y hy hxy
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hx hy
              simp only at hxy
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with h | h
              · apply key x y (by have := hx.2; omega) h _ hx.1.2 hy.1.2
                have := Nat.div_add_mod x H
                have := Nat.div_add_mod y H
                have := Nat.mod_lt x (by omega : 0 < H)
                have := Nat.mod_lt y (by omega : 0 < H)
                rw [hxy] at *
                generalize H * (y / H) = t at *
                omega
              · apply key y x (by have := hy.2; omega) h _ hy.1.2 hx.1.2
                have := Nat.div_add_mod x H
                have := Nat.div_add_mod y H
                have := Nat.mod_lt x (by omega : 0 < H)
                have := Nat.mod_lt y (by omega : 0 < H)
                rw [hxy] at *
                generalize H * (y / H) = t at *
                omega
        _ = N / H + 1 := Finset.card_range _
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * (M + 1) / ε)
  refine ⟨N0, fun N hN => ?_⟩
  have hNR : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (lt_trans (by positivity) hN0) hNR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h1 : (((Finset.Icc 1 N).filter P).card : ℝ) ≤ M + ((N : ℝ) / H + 1) := by
    have := hcard N
    have h2 : ((N / H : ℕ) : ℝ) ≤ (N : ℝ) / H := Nat.cast_div_le
    calc (((Finset.Icc 1 N).filter P).card : ℝ) ≤ ((M + (N / H + 1) : ℕ) : ℝ) := by
          exact_mod_cast this
      _ ≤ _ := by push_cast; linarith
  rw [div_lt_iff₀ hNpos]
  have hA : 2 * (M + 1) < ε * N := by
    rw [div_lt_iff₀ hε] at hN0; nlinarith
  have hB : 2 * ((N : ℝ) / H) < ε * N := by
    rw [div_lt_iff₀ hε] at hH
    rw [← mul_div_assoc, div_lt_iff₀ hHpos]
    nlinarith
  linarith

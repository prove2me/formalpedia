-- Prove2me | solution 1 for ColourApproxDecode.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:47:42.946888+00:00
-- url     : https://prove2.me/submissions/3970389f-d036-4538-b1e4-2f2b25878876

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ColourApproxDecode

namespace CAD11

lemma verts_coords (f : Tri) : ∀ w ∈ verts f,
    (w.1 = f.2.1 ∨ w.1 = f.2.1 + 1) ∧ (w.2 = f.2.2 ∨ w.2 = f.2.2 + 1) := by
  intro w hw
  obtain ⟨c, u, v⟩ := f
  simp only [verts, QECDecodingHardness.AllThree.triangleVertices] at hw
  cases c
  · simp only [Bool.false_eq_true, if_false, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · simp only [if_true, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp

lemma straddle (X D : ℤ) (hD : 0 < D) (h : X / D ≠ (X + 1) / D) :
    X % D = D - 1 ∧ (X + 1) % D = 0 := by
  have h1 : X = D * (X / D) + X % D := (Int.mul_ediv_add_emod X D).symm
  have hr0 : 0 ≤ X % D := Int.emod_nonneg _ hD.ne'
  have hr1 : X % D < D := Int.emod_lt_of_pos _ hD
  by_cases hr : X % D + 1 < D
  · exfalso
    apply h
    have : (X + 1) / D = X / D := by
      rw [show X + 1 = (X % D + 1) + D * (X / D) by linarith, Int.add_mul_ediv_left _ _ hD.ne']
      rw [Int.ediv_eq_zero_of_lt (by linarith) hr, zero_add]
    exact this.symm
  · have hXD : X % D = D - 1 := by omega
    refine ⟨hXD, ?_⟩
    rw [show X + 1 = 0 + D * (X / D + 1) by linarith, Int.add_mul_emod_self_left]
    simp

/-- A level-`i` boundary error crosses a vertical or a horizontal level-`i` grid line. -/
lemma boundary_cross (ℓ : ℕ) (o : ℤ × ℤ) (i : ℕ) (x : Tri) (h : IsBoundaryErr ℓ o i x) :
    (x.2.1 + 1 - o.1) % (2 : ℤ) ^ (ℓ - i) = 0 ∨ (x.2.2 + 1 - o.2) % (2 : ℤ) ^ (ℓ - i) = 0 := by
  obtain ⟨p, hp, q, hq, _, _, hne⟩ := h
  have hpc := verts_coords x p hp
  have hqc := verts_coords x q hq
  have hS : (2 : ℤ) ^ (ℓ + 1 - (i + 1)) = 2 ^ (ℓ - i) := by congr 1; omega
  have hSpos : (0 : ℤ) < 2 ^ (ℓ - i) := by positivity
  simp only [rhombusIdx, hS, ne_eq, Prod.mk.injEq, not_and_or] at hne
  rcases hne with hx | hy
  · left
    have hne' : (x.2.1 - o.1) / 2 ^ (ℓ - i) ≠ (x.2.1 - o.1 + 1) / 2 ^ (ℓ - i) := by
      intro heq
      apply hx
      rcases hpc.1 with h1 | h1 <;> rcases hqc.1 with h2 | h2 <;> rw [h1, h2] <;>
        first | rfl | (rw [show x.2.1 + 1 - o.1 = x.2.1 - o.1 + 1 by ring]; first
          | exact heq | exact heq.symm)
    have := (straddle _ _ hSpos hne').2
    rwa [show x.2.1 - o.1 + 1 = x.2.1 + 1 - o.1 by ring] at this
  · right
    have hne' : (x.2.2 - o.2) / 2 ^ (ℓ - i) ≠ (x.2.2 - o.2 + 1) / 2 ^ (ℓ - i) := by
      intro heq
      apply hy
      rcases hpc.2 with h1 | h1 <;> rcases hqc.2 with h2 | h2 <;> rw [h1, h2] <;>
        first | rfl | (rw [show x.2.2 + 1 - o.2 = x.2.2 - o.2 + 1 by ring]; first
          | exact heq | exact heq.symm)
    have := (straddle _ _ hSpos hne').2
    rwa [show x.2.2 - o.2 + 1 = x.2.2 + 1 - o.2 by ring] at this

/-- In a window of `L` consecutive integers at most `L / S` lie in a fixed residue class. -/
lemma count_residue (L S w : ℤ) (hS : 0 < S) (k : ℤ) (hk : L = S * k) (hL : 0 < L) :
    ((Finset.Icc (-L) (-1)).filter (fun z => (w - z) % S = 0)).card ≤ k.toNat := by
  classical
  have hk0 : 0 < k := by
    by_contra h
    push Not at h
    have : S * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS.le h
    linarith
  have hmaps : ∀ z ∈ (Finset.Icc (-L) (-1)).filter (fun z => (w - z) % S = 0),
      ((z + L) / S).toNat ∈ Finset.range k.toNat := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_Icc] at hz
    rw [Finset.mem_range]
    have h0 : 0 ≤ (z + L) / S := Int.ediv_nonneg (by linarith) hS.le
    have h1 : (z + L) / S < k := by
      rw [Int.ediv_lt_iff_lt_mul hS]
      rw [hk] at hz ⊢
      linarith
    omega
  have hinj : Set.InjOn (fun z => ((z + L) / S).toNat)
      ↑((Finset.Icc (-L) (-1)).filter (fun z => (w - z) % S = 0)) := by
    intro z1 hz1 z2 hz2 heq
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hz1 hz2
    simp only at heq
    have h01 : 0 ≤ (z1 + L) / S := Int.ediv_nonneg (by linarith) hS.le
    have h02 : 0 ≤ (z2 + L) / S := Int.ediv_nonneg (by linarith) hS.le
    have hq : (z1 + L) / S = (z2 + L) / S := by omega
    have hr : ∀ z, (w - z) % S = 0 → (z + L) % S = (w + L) % S := by
      intro z hz
      have : Int.ModEq S (z + L) (w + L) := by
        rw [Int.modEq_iff_dvd, show w + L - (z + L) = w - z by ring]
        exact Int.dvd_of_emod_eq_zero hz
      exact this
    have e1 := Int.mul_ediv_add_emod (z1 + L) S
    have e2 := Int.mul_ediv_add_emod (z2 + L) S
    rw [hr z1 hz1.2] at e1
    rw [hr z2 hz2.2, ← hq] at e2
    linarith
  calc ((Finset.Icc (-L) (-1)).filter (fun z => (w - z) % S = 0)).card
      ≤ (Finset.range k.toNat).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = k.toNat := Finset.card_range _

open Classical in
lemma count_boundary (ℓ i : ℕ) (hi : i ≤ ℓ) (x : Tri) :
    ((offsets ℓ).filter (fun o => IsBoundaryErr ℓ o i x)).card ≤ 2 * (2 ^ i * 2 ^ ℓ) := by
  set L : ℤ := 2 ^ ℓ with hL
  set S : ℤ := 2 ^ (ℓ - i) with hSdef
  have hSpos : 0 < S := by positivity
  have hLpos : 0 < L := by positivity
  have hLS : L = S * 2 ^ i := by rw [hL, hSdef, ← pow_add]; congr 1; omega
  have hcardI : (Finset.Icc (-L) (-1)).card = 2 ^ ℓ := by
    rw [Int.card_Icc, show -1 + 1 - -L = L by ring, hL]
    exact Int.toNat_pow_of_nonneg (by norm_num) ℓ |>.trans (by simp)
  have hk : ((2 : ℤ) ^ i).toNat = 2 ^ i := by
    rw [Int.toNat_pow_of_nonneg (by norm_num)]
    simp
  have hsub : (offsets ℓ).filter (fun o => IsBoundaryErr ℓ o i x) ⊆
      ((Finset.Icc (-L) (-1)).filter (fun z => (x.2.1 + 1 - z) % S = 0) ×ˢ
        Finset.Icc (-L) (-1)) ∪
      (Finset.Icc (-L) (-1) ×ˢ
        (Finset.Icc (-L) (-1)).filter (fun z => (x.2.2 + 1 - z) % S = 0)) := by
    intro o ho
    rw [Finset.mem_filter] at ho
    obtain ⟨hoff, hb⟩ := ho
    have hoff' := hoff
    simp only [offsets, Finset.mem_product] at hoff'
    rw [Finset.mem_union]
    rcases boundary_cross ℓ o i x hb with h | h
    · left
      rw [Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨hoff'.1, by rw [hSdef]; exact h⟩, hoff'.2⟩
    · right
      rw [Finset.mem_product, Finset.mem_filter]
      exact ⟨hoff'.1, hoff'.2, by rw [hSdef]; exact h⟩
  have hc1 := count_residue L S (x.2.1 + 1) hSpos (2 ^ i) hLS hLpos
  have hc2 := count_residue L S (x.2.2 + 1) hSpos (2 ^ i) hLS hLpos
  rw [hk] at hc1 hc2
  calc ((offsets ℓ).filter (fun o => IsBoundaryErr ℓ o i x)).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ = ((Finset.Icc (-L) (-1)).filter (fun z => (x.2.1 + 1 - z) % S = 0)).card * 2 ^ ℓ +
        2 ^ ℓ * ((Finset.Icc (-L) (-1)).filter (fun z => (x.2.2 + 1 - z) % S = 0)).card := by
        rw [Finset.card_product, Finset.card_product, hcardI]
    _ ≤ 2 ^ i * 2 ^ ℓ + 2 ^ ℓ * 2 ^ i := by
        apply add_le_add
        · exact Nat.mul_le_mul_right _ hc1
        · exact Nat.mul_le_mul_left _ hc2
    _ = 2 * (2 ^ i * 2 ^ ℓ) := by ring

open Classical in
lemma fixCost_le (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) (x : Tri) :
    fixCost ℓ o M x ≤ ∑ i ∈ Finset.range (ℓ - 1),
      (if IsBoundaryErr ℓ o i x then 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) else 0) := by
  have hnn : ∀ i ∈ Finset.range (ℓ - 1), 0 ≤ (if IsBoundaryErr ℓ o i x then
      11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) else 0) := by
    intro i _
    split_ifs <;> positivity
  have key : ∀ i0 : ℕ, IsBoundaryErr ℓ o i0 x → i0 < ℓ - 1 →
      11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i0 * M) ≤ ∑ i ∈ Finset.range (ℓ - 1),
        (if IsBoundaryErr ℓ o i x then 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) else 0) := by
    intro i0 hb hlt
    have := Finset.single_le_sum hnn (Finset.mem_range.mpr hlt)
    simp only [hb, if_true] at this
    exact this
  unfold fixCost
  split_ifs with h
  · exact key _ (Nat.find_spec (p := fun i => IsBoundaryErr ℓ o i x) _)
      (lt_of_le_of_lt (Nat.find_min' (p := fun i => IsBoundaryErr ℓ o i x) _ h.choose_spec.2.1)
        (by have := h.choose_spec.1; omega))
  · exact Finset.sum_nonneg hnn

end CAD11

open Classical in
open CAD11 in
theorem solution (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (M : ℕ) (hM : IsPow2 M) (x : Tri) :
    (∑ o ∈ offsets ℓ, fixCost ℓ o M x) / ((2 : ℝ) ^ ℓ) ^ 2 ≤
      22 * Real.logb 2 (2 ^ ℓ) / (3 * M) := by
  have hMpos : (0 : ℝ) < M := by
    obtain ⟨m, rfl⟩ := hM
    positivity
  have hsum : ∑ o ∈ offsets ℓ, fixCost ℓ o M x ≤
      ((ℓ - 1 : ℕ) : ℝ) * (22 * ((2 : ℝ) ^ ℓ) ^ 2 / (3 * M)) := by
    calc ∑ o ∈ offsets ℓ, fixCost ℓ o M x
        ≤ ∑ o ∈ offsets ℓ, ∑ i ∈ Finset.range (ℓ - 1),
            (if IsBoundaryErr ℓ o i x then 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) else 0) :=
          Finset.sum_le_sum (fun o _ => fixCost_le ℓ o M x)
      _ = ∑ i ∈ Finset.range (ℓ - 1), ∑ o ∈ offsets ℓ,
            (if IsBoundaryErr ℓ o i x then 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) else 0) :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range (ℓ - 1),
            (((offsets ℓ).filter (fun o => IsBoundaryErr ℓ o i x)).card : ℝ) *
              (11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (ℓ - 1), ((2 * (2 ^ i * 2 ^ ℓ) : ℕ) : ℝ) *
              (11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M)) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi' : i ≤ ℓ := by rw [Finset.mem_range] at hi; omega
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast count_boundary ℓ i hi' x
      _ = ∑ i ∈ Finset.range (ℓ - 1), 22 * ((2 : ℝ) ^ ℓ) ^ 2 / (3 * M) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          push_cast
          field_simp
          ring
      _ = ((ℓ - 1 : ℕ) : ℝ) * (22 * ((2 : ℝ) ^ ℓ) ^ 2 / (3 * M)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlog : Real.logb 2 (2 ^ ℓ) = ℓ := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog, div_le_iff₀ (by positivity)]
  calc ∑ o ∈ offsets ℓ, fixCost ℓ o M x
      ≤ ((ℓ - 1 : ℕ) : ℝ) * (22 * ((2 : ℝ) ^ ℓ) ^ 2 / (3 * M)) := hsum
    _ ≤ (ℓ : ℝ) * (22 * ((2 : ℝ) ^ ℓ) ^ 2 / (3 * M)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le ℓ 1
    _ = 22 * ↑ℓ / (3 * ↑M) * ((2 : ℝ) ^ ℓ) ^ 2 := by ring

-- Prove2me | solution 1 for LefebvreVariations.steiner_witt_s5_6_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T14:42:42.494918+00:00
-- url     : https://prove2.me/submissions/bdb6e244-dd9f-4dde-944b-1605ca5173f4

import Definitions.hex_f6.hex_d5.Def_SteinerSystem
import Mathlib

open Finset

namespace SteinerMask

/-- The subset of `Fin n` whose indicator bits are the binary digits of `m`. -/
def toFS (n m : ℕ) : Finset (Fin n) := univ.filter (fun i => m.testBit i.val)

/-- Number of set bits of `x` below `n`. -/
def pc (n x : ℕ) : ℕ := #((range n).filter (fun j => x.testBit j))

/-- The bitmask `∑ i ∈ c, 2 ^ i` of a subset of `Fin n`. -/
def ofFS {n : ℕ} (c : Finset (Fin n)) : ℕ := ∑ j ∈ c.map Fin.valEmbedding, 2 ^ j

def checkSized (n k : ℕ) (L : List ℕ) : Bool := L.all (fun m => pc n m == k)

def checkCover (n t : ℕ) (L : List ℕ) : Bool :=
  (List.range (2 ^ n)).all
    (fun x => pc n x != t || (L.filter (fun m => x &&& m == x)).length == 1)

lemma testBit_ofFS {n : ℕ} (c : Finset (Fin n)) (j : ℕ) :
    (ofFS c).testBit j = true ↔ j ∈ c.map Fin.valEmbedding := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, ofFS, Finset.toFinset_bitIndices_sum_two_pow]

lemma toFS_ofFS {n : ℕ} (c : Finset (Fin n)) : toFS n (ofFS c) = c := by
  ext i
  simp [toFS, testBit_ofFS, Fin.val_inj]

lemma ofFS_lt {n : ℕ} (c : Finset (Fin n)) : ofFS c < 2 ^ n :=
  Nat.geomSum_lt le_rfl (by simp)

lemma map_toFS (n m : ℕ) :
    (toFS n m).map Fin.valEmbedding = (range n).filter (fun j => m.testBit j) := by
  ext j
  simp only [toFS, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hj, hb⟩
    exact ⟨⟨j, hj⟩, hb, rfl⟩

lemma card_toFS (n m : ℕ) : #(toFS n m) = pc n m := by
  rw [pc, ← map_toFS, card_map]

lemma subset_toFS_iff {n : ℕ} (c : Finset (Fin n)) (m : ℕ) :
    c ⊆ toFS n m ↔ ofFS c &&& m = ofFS c := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land]
    cases hx : (ofFS c).testBit j
    · rfl
    · have hj : j ∈ c.map Fin.valEmbedding := (testBit_ofFS c j).mp hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      have := h hi
      simp only [toFS, mem_filter, mem_univ, true_and] at this
      simp [this]
  · intro h i hi
    have hx : (ofFS c).testBit i = true :=
      (testBit_ofFS c i).mpr (mem_map_of_mem _ hi)
    rw [← h, Nat.testBit_land] at hx
    simp only [toFS, mem_filter, mem_univ, true_and]
    simp only [Bool.and_eq_true] at hx
    exact hx.2

lemma sized_of_check {n k : ℕ} (L : List ℕ) (h : checkSized n k L = true) :
    ∀ b ∈ (L.map (toFS n)).toFinset, #b = k := by
  intro b hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  have := List.all_eq_true.mp h m hm
  rw [card_toFS]
  simpa using this

lemma cover_of_check {n t : ℕ} (L : List ℕ) (h : checkCover n t L = true)
    (c : Finset (Fin n)) (hc : #c = t) : ∃! b ∈ (L.map (toFS n)).toFinset, c ⊆ b := by
  have hx : ofFS c ∈ List.range (2 ^ n) := List.mem_range.mpr (ofFS_lt c)
  have h1 := List.all_eq_true.mp h (ofFS c) hx
  have hpc : pc n (ofFS c) = t := by rw [← card_toFS, toFS_ofFS, hc]
  simp only [hpc, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1
  obtain ⟨m, hm⟩ := List.length_eq_one_iff.mp h1
  have hmem : m ∈ L.filter (fun m => ofFS c &&& m == ofFS c) := by rw [hm]; simp
  rw [List.mem_filter, beq_iff_eq] at hmem
  refine ⟨toFS n m, ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hmem.1),
    (subset_toFS_iff c m).mpr hmem.2⟩, ?_⟩
  rintro b' ⟨hb', hcb'⟩
  obtain ⟨m', hm'L, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb')
  have : m' ∈ L.filter (fun m => ofFS c &&& m == ofFS c) :=
    List.mem_filter.mpr ⟨hm'L, beq_iff_eq.mpr ((subset_toFS_iff c m').mp hcb')⟩
  rw [hm, List.mem_singleton] at this
  rw [this]

end SteinerMask

/-- Bitmasks of the 132 blocks: the PSL(2,11) orbit of {∞,1,3,4,5,9} on the projective line
over F₁₁, with ∞ written as 11. -/
def s5612Masks : List ℕ := [543, 2095, 207, 1295, 183, 343, 3095, 1127, 807, 2631, 2439, 1671, 315, 1115, 2203, 619, 1195, 2379, 907, 3595, 2163, 1587, 723, 1427, 2835, 483, 2723, 3363, 3267, 1859, 125, 1181, 2333, 429, 1581, 845, 3149, 2701, 1333, 2613, 2261, 1621, 917, 741, 2405, 3237, 1477, 3845, 697, 3129, 473, 2649, 1817, 2281, 1385, 2857, 1737, 3465, 1265, 881, 2481, 3409, 3729, 3681, 1953, 3009, 1086, 2142, 414, 366, 686, 1614, 3214, 2830, 630, 2358, 1238, 2710, 1814, 2278, 1446, 3622, 966, 3398, 250, 2618, 858, 1690, 3354, 3178, 2474, 1834, 1482, 2762, 1394, 946, 3250, 2514, 3666, 1762, 2914, 3970, 2236, 828, 732, 1372, 3612, 1260, 2668, 3372, 2508, 1932, 500, 3188, 1716, 2900, 3476, 1892, 2980, 3780, 2424, 1656, 1464, 3288, 2968, 1000, 3752, 3912, 2800, 3888, 2000, 3552]

lemma s5612_sized_check : SteinerMask.checkSized 12 6 s5612Masks = true := by decide +kernel

lemma s5612_cover_check : SteinerMask.checkCover 12 5 s5612Masks = true := by decide +kernel

theorem solution : Nonempty (SteinerSystem 12 6 5) :=
  ⟨{ blocks := (s5612Masks.map (SteinerMask.toFS 12)).toFinset,
      sized := SteinerMask.sized_of_check s5612Masks s5612_sized_check,
      cover := SteinerMask.cover_of_check s5612Masks s5612_cover_check }⟩

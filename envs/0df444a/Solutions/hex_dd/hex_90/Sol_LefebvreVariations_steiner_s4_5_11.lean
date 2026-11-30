-- Prove2me | solution 1 for LefebvreVariations.steiner_s4_5_11
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T14:41:50.95922+00:00
-- url     : https://prove2.me/submissions/d9ef0d5b-2668-48d4-97b9-3b2b9cb6989c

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

/-- Bitmasks of the 66 blocks: the blocks of S(5,6,12) through ∞ with ∞ removed, where
S(5,6,12) is the PSL(2,11) orbit of {∞,1,3,4,5,9}. -/
def s411Masks : List ℕ := [47, 1047, 583, 391, 155, 331, 1547, 115, 787, 675, 1315, 1219, 285, 1101, 653, 565, 213, 357, 1189, 1797, 1081, 601, 233, 809, 1417, 433, 1361, 1681, 1633, 961, 94, 1166, 782, 310, 662, 230, 1574, 1350, 570, 1306, 1130, 426, 714, 1202, 466, 1618, 866, 1922, 188, 1564, 620, 1324, 460, 1140, 852, 1428, 932, 1732, 376, 1240, 920, 1704, 1864, 752, 1840, 1504]

lemma s411_sized_check : SteinerMask.checkSized 11 5 s411Masks = true := by decide +kernel

lemma s411_cover_check : SteinerMask.checkCover 11 4 s411Masks = true := by decide +kernel

theorem solution : Nonempty (SteinerSystem 11 5 4) :=
  ⟨{ blocks := (s411Masks.map (SteinerMask.toFS 11)).toFinset,
      sized := SteinerMask.sized_of_check s411Masks s411_sized_check,
      cover := SteinerMask.cover_of_check s411Masks s411_cover_check }⟩

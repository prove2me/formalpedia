-- Prove2me | solution 1 for syracuse_primitive_word_residual_after_190537_adjacent_swaps
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:01:00.713115+00:00
-- url     : https://prove2.me/submissions/d0b4d32b-4329-41d8-a54f-69051effcaf3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e9.hex_2f.Thm_syracuse_anchored_double_adjacent_swaps_nondivisible_at_period_190537
import Theorems.hex_d2.hex_57.Thm_syracuse_primitive_word_residual_after_190537_anchored_double_swaps

set_option autoImplicit false

private theorem two_le_of_positive_ne_one {a : ℕ} (ha : 0 < a) (hn : a ≠ 1) :
    2 ≤ a := by omega

private theorem sum_at_first_candidate (w : List ℕ) (hLength : w.length = 190537)
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b) :
    w.sum = 301994 := by
  obtain ⟨a, b, ha, hb, hp, hk⟩ := hcoords
  have total : 111202*a + 79335*b = 190537 := hp.symm.trans hLength
  have aOne : a = 1 := by
    by_contra h
    have hlarge : 111202 * 2 ≤ 111202 * a :=
      Nat.mul_le_mul_left _ (two_le_of_positive_ne_one ha h)
    have impossible := (hlarge.trans (Nat.le_add_right _ _)).trans_eq total
    exact (by decide : ¬ (111202 * 2 ≤ 190537)) impossible
  have bOne : b = 1 := by
    by_contra h
    have hlarge : 79335 * 2 ≤ 79335 * b :=
      Nat.mul_le_mul_left _ (two_le_of_positive_ne_one hb h)
    have impossible := (Nat.add_le_add_left hlarge (111202 * a)).trans_eq total
    rw [aOne] at impossible
    exact (by decide : ¬ (111202 * 1 + 79335 * 2 ≤ 190537)) impossible
  rw [aOne, bOne] at hk
  exact hk

private theorem swapped_length (e : ℕ → ℕ) (i : ℕ)
    (hiLo : 2 ≤ i) (hiHi : i < 190536) :
    ([2,1] ++ (List.range' 2 (i-2)).map e ++ [e (i+1),e i] ++
      (List.range' (i+2) (190537-(i+2))).map e).length = 190537 := by
  simp only [List.length_append, List.length_map, List.length_range',
    List.length_cons, List.length_nil]
  omega

private theorem transfer_nondivisibility (w v : List ℕ) (hw : w = v)
    (hlen : w.length = 190537) (hsum : w.sum = 301994)
    (hexclude : ¬ (2 ^ (301994 : ℕ) - 3 ^ (190537 : ℕ)) ∣ syracuseAffineConstant v) :
    ¬ (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  intro divisor
  rw [hsum, hlen, hw] at divisor
  exact hexclude divisor

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hlength : 7621 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length)
    (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2887463 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤
        syracuseAffineConstant (w.rotate d))
    (hsparse : (w.length = 7621 ∧ w.sum = 12079) ∨ 8286 ≤ w.length)
    (hcandidate : 92011 * (50508 * w.length / 31867 + 1) < 145834 * w.length)
    (hadj : 99991 * (50508 * w.length / 31867 + 1) < 158482 * w.length)
    (htriple : 69866 * (50508 * w.length / 31867 + 1) < 110735 * w.length)
    (hlarge : 73297 * (50508 * w.length / 31867 + 1) < 116173 * w.length)
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 665*a + 10946*b ∧ w.sum = 1054*a + 17349*b ∧ 2*a < 15*b ∧ 10*b < 3*a)
    (hunbalanced : ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum)
    (hcoords247 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 31867*a + 15601*b ∧ w.sum = 50508*a + 24727*b)
    (hcoords1241 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 31867*a + 47468*b ∧ w.sum = 50508*a + 75235*b)
    (hcoords6148 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
    (hnotAdjacentSwap : ¬ (∃ i d : ℕ, i < 190537 ∧
      let e := fun j : ℕ => (j+1)*301994/190537 - j*301994/190537
      let v :=
        if i = 190536 then (List.range' 1 190535).map e ++ [e 0, e 190536]
        else (List.range' 0 i).map e ++ [e (i+1), e i] ++
          (List.range' (i+2) (190537-(i+2))).map e
      w = v.rotate d)) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  by_cases h : ∃ i d : ℕ, 2 ≤ i ∧ i < 190536 ∧
        let e := fun j : ℕ => (j+1)*301994/190537 - j*301994/190537
        let v := [2,1] ++ (List.range' 2 (i-2)).map e ++ [e (i+1),e i] ++
          (List.range' (i+2) (190537-(i+2))).map e
        w = v.rotate d
  · obtain ⟨i, d, hiLo, hiHi, hw⟩ := h
    let e := fun j : ℕ => (j+1)*301994/190537 - j*301994/190537
    let v := [2,1] ++ (List.range' 2 (i-2)).map e ++ [e (i+1),e i] ++
      (List.range' (i+2) (190537-(i+2))).map e
    have hv : w = v.rotate d := hw
    have hLength : w.length = 190537 := calc
      w.length = (v.rotate d).length := congrArg List.length hv
      _ = v.length := List.length_rotate v d
      _ = 190537 := swapped_length e i hiLo hiHi
    have hSum := sum_at_first_candidate w hLength hcoords6148
    exact transfer_nondivisibility w (v.rotate d) hv hLength hSum
      (syracuse_anchored_double_adjacent_swaps_nondivisible_at_period_190537 i d hiLo hiHi)
  · exact syracuse_primitive_word_residual_after_190537_anchored_double_swaps w hpositive hlength hprimitive hgap
      hlow hlowSharp hbaselineBudget hrotatedBaseline hsparse hcandidate hadj htriple hlarge
      hcoords hunbalanced hcoords247 hcoords1241 hcoords6148 hnotAdjacentSwap h

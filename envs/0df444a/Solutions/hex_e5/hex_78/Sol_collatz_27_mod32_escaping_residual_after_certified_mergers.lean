-- Prove2me | solution 1 for collatz_27_mod32_escaping_residual_after_certified_mergers
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:19:35.840909+00:00
-- url     : https://prove2.me/submissions/1c1effb3-f882-4ebe-b98b-5a8869f0771b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ef.hex_05.Thm_syracuse_valuation_windows_distinct_under_height_bound
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Theorems.hex_9e.hex_e8.Thm_collatz_reaches_syracuse_iterate
import Theorems.hex_29.hex_fe.Thm_collatz_iterate_halving
import Theorems.hex_9a.hex_6e.Thm_collatz_nonmerging_scaled_syracuse_prefix_drift_count
import Theorems.hex_22.hex_82.Thm_collatz_27_mod32_escaping_residual_after_drift_and_valuation_windows

set_option maxRecDepth 16384

private theorem syracuseStep_is_odd (n : ℕ) : ¬ Even (syracuseStep n) := by
  rw [Nat.even_iff, ← Nat.dvd_iff_mod_eq_zero]
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)

private theorem syracuseOrbit_odd (n i : ℕ) (hn : ¬ Even n) :
    ¬ Even (syracuseStep^[i] n) := by
  cases i with
  | zero => exact hn
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact syracuseStep_is_odd _

private theorem syracuse_positive_ordinary_time (x i : ℕ) (hodd : ¬ Even x) (hi : 0 < i) :
    ∃ t : ℕ, 0 < t ∧ collatzStep^[t] x = syracuseStep^[i] x := by
  let k := (3 * x + 1).factorization 2
  have first : collatzStep^[k + 1] x = syracuseStep x := by
    rw [Function.iterate_succ_apply, show collatzStep x = 3 * x + 1 by simp [collatzStep, hodd]]
    exact collatz_iterate_halving k (3 * x + 1) (Nat.ordProj_dvd _ _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨b, hb⟩ := collatz_reaches_syracuse_iterate (syracuseStep x) (syracuseStep_is_odd x) j
  refine ⟨b + (k + 1), by omega, ?_⟩
  rw [Function.iterate_add_apply, first, hb, Function.iterate_succ_apply]

private theorem syracuse_injective_from_ordinary_escape (n : ℕ) (hodd : ¬ Even n)
    (hescape : ∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u ≤ t → H < collatzStep^[t] n) :
    Function.Injective (fun i : ℕ => syracuseStep^[i] n) := by
  have noRepeat : ∀ i j : ℕ, i < j → syracuseStep^[i] n ≠ syracuseStep^[j] n := by
    intro i j hij heq
    let z := syracuseStep^[i] n
    obtain ⟨a, ha⟩ := collatz_reaches_syracuse_iterate n hodd i
    have fastPeriod : syracuseStep^[j - i] z = z := by
      dsimp [z]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact heq.symm
    obtain ⟨p, hp, hperiod⟩ :=
      syracuse_positive_ordinary_time z (j - i) (syracuseOrbit_odd n i hodd) (by omega)
    rw [fastPeriod] at hperiod
    obtain ⟨u, hlate⟩ := hescape z
    have hu : u ≤ p * u + a :=
      (Nat.le_mul_of_pos_left u hp).trans (Nat.le_add_right _ _)
    have comesBack : collatzStep^[p * u + a] n = z := by
      rw [Function.iterate_add_apply, ha, Function.iterate_mul]
      exact Function.iterate_fixed hperiod u
    exact (Nat.lt_irrefl z) (comesBack ▸ hlate (p * u + a) hu)
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (noRepeat i j hlt hij)
  · exact heq
  · exact False.elim (noRepeat j i hgt hij.symm)

theorem solution (n T : ℕ)
    (hlarge : 1358954496 ≤ n) (hclass : n % 32 = 27)
    (hmod9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7)
    (hpreimage : ∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n))
    (h81 : n % 81 ≠ 10)
    (h9216 : n % 9216 ≠ 1563)
    (havoid : ∀ a m : ℕ, 3 * 2 ^ (a + m) ≤ 3 ^ m →
      ¬ 3 ^ m ∣ 2 ^ a * (3 * n + 1) + 1)
    (hescape : ∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u ≤ t → H < collatzStep^[t] n)
    (hfloor : ∀ t e q : ℕ, 0 < q → ¬ 2 ∣ q → ¬ 3 ∣ q →
      collatzStep^[t] n = 2^e*q → 1291845632 ≤ q)
    (hT : ∀ t : ℕ, T ≤ t → n^4 < collatzStep^[t] n)
    (hsearch : ¬ (∃ t : ℕ, t < T ∧ ∃ x e h q : ℕ → ℕ,
      x 0 = collatzStep^[t] n ∧ 0 < x 3 ∧ x 3 < n ∧
      (∀ i < 3, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
         x (i+1)+1 = 2^(h i)*q i) ∧
      (∀ i < 3, 2^(e i)*x i+1 < n^((3-i)+1))))
    (hcount : ∀ s L : ℕ, 0 < L →
      let y := syracuseStep^[s+1] n
      let E := ((Finset.range L).filter fun k =>
        3^k ≤ 2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2)).card
      (n-1+E)^9*(n-6) ≤ y^9*(n-6+6*((L+1)/2)))
    (hcert : syracuseAffineCertificate 256 (n % 2 ^ 256) = false)
    (hternary : ¬ (n % 19683 ∈ ([154, 433, 1384, 1663, 2134, 2548, 3268, 3364,
      3970, 4249, 4498, 4816, 5671, 5815, 6382, 6517,
      6805, 7516, 8227, 8650, 9352, 11053, 11197, 12187,
      12898, 13312, 14032, 15013, 15580, 17146, 17281, 18376] : List ℕ)))
    (hbinary : ¬ (∃ bits residue steps : ℕ,
      (bits, residue, steps) ∈ ([
  (257, 191648795, 162), (257, 198785275, 162), (257, 234276859, 162),
  (257, 915057051, 162), (257, 953132827, 162), (257, 1262837275, 162),
  (257, 1825729787, 162), (257, 1842460443, 162), (257, 2081097499, 162),
  (259, 838316283, 163), (259, 1342883611, 163), (259, 1863221851, 163),
  (260, 246666523, 164), (260, 527881499, 164), (260, 805914395, 164),
  (260, 847229179, 164), (260, 901618971, 164), (260, 1074864155, 164),
  (260, 1849864443, 164), (262, 573489307, 165), (262, 573518619, 165),
  (262, 913720347, 165), (262, 1081913947, 165), (262, 1890844443, 165),
  (264, 251159387, 166), (264, 520002331, 166), (264, 753092603, 166),
  (265, 140394587, 167), (265, 219259131, 167), (265, 479876379, 167),
  (265, 490362651, 167), (265, 1627612955, 167), (265, 1925157115, 167),
  (267, 881327899, 168), (268, 412110619, 169), (268, 636771867, 169),
  (268, 1028372571, 169), (268, 1065929883, 169), (268, 1311435803, 169),
  (268, 1438845723, 169), (268, 1806501147, 169), (270, 391579419, 170),
  (270, 1225293083, 170), (272, 241415963, 171), (272, 261678363, 171),
  (272, 1324815003, 171), (272, 1437996827, 171), (272, 1481369691, 171),
  (273, 193618011, 172), (273, 2011267355, 172), (275, 287206651, 173),
  (276, 670837851, 174), (276, 852146267, 174), (276, 1816609371, 174),
  (276, 1858574427, 174), (278, 1088854811, 175), (278, 1649395483, 175),
  (279, 550208667, 176), (279, 1637817115, 176), (279, 1638570779, 176),
  (279, 1773083419, 176), (279, 1795760155, 176), (281, 183238907, 177),
  (281, 551313435, 177), (281, 581934107, 177), (281, 1009951131, 177),
  (281, 1534127387, 177), (281, 1657929499, 177), (283, 1455837435, 178),
  (286, 20132507, 180), (286, 1080727643, 180), (286, 1818225051, 180),
  (287, 647336603, 181), (289, 401306907, 182), (289, 1799475035, 182),
  (291, 1809368347, 183), (291, 1996118811, 183), (292, 640431195, 184),
  (292, 1136874779, 184), (294, 272473947, 185), (294, 1218245915, 185),
  (294, 1608327419, 185), (295, 1009639195, 186), (297, 841058075, 187),
  (297, 1012039419, 187), (297, 1707352859, 187), (300, 1734541595, 189),
  (303, 1657249627, 191), (306, 1473110779, 193), (308, 56924955, 194),
  (314, 383606875, 198), (319, 1809212059, 201), (324, 293824283, 204),
  (325, 1309431803, 205), (329, 348236187, 207), (333, 367853339, 210),
  (335, 1467707995, 211), (338, 217987163, 213), (346, 1802411547, 218),
  (348, 661398811, 219), (356, 1232261787, 224), (360, 2115185915, 227)
] : List (ℕ × ℕ × ℕ)) ∧
      n % 2 ^ bits = residue)) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by
  classical
  by_contra hno
  have hodd : ¬ Even n := by
    rw [Nat.even_iff]
    omega
  have hlarge7 : 7 ≤ n := Nat.le_trans (by decide : 7 ≤ 1358954496) hlarge
  have inj := syracuse_injective_from_ordinary_escape n hodd hescape
  have tailInj (s : ℕ) : Function.Injective (fun i : ℕ => syracuseStep^[i] (syracuseStep^[s] n)) := by
    intro i j heq
    change syracuseStep^[i] (syracuseStep^[s] n) =
      syracuseStep^[j] (syracuseStep^[s] n) at heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at heq
    exact Nat.add_right_cancel (inj heq)
  apply hno
  refine collatz_27_mod32_escaping_residual_after_drift_and_valuation_windows
    n T hlarge hclass hmod9 hpreimage h81 h9216 havoid hescape hfloor hT hsearch hcount hcert
    hternary hbinary ?_ ?_
  · intro s L q hq hL
    exact collatz_nonmerging_scaled_syracuse_prefix_drift_count n s L q hq hlarge7 hodd hno hL
      (tailInj (s+1)).injOn
  · intro s m k hheight
    exact syracuse_valuation_windows_distinct_under_height_bound (syracuseStep^[s] n) m k
      (Nat.not_even_iff_odd.mp (syracuseOrbit_odd n s hodd)) hheight (tailInj s).injOn

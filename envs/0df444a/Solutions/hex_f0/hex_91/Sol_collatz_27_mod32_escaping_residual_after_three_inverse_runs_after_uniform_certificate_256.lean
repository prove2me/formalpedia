-- Prove2me | solution 1 for collatz_27_mod32_escaping_residual_after_three_inverse_runs_after_uniform_certificate_256
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:07:21.654298+00:00
-- url     : https://prove2.me/submissions/a4bfc389-6cb6-48c1-a40b-14446102b584
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5c.hex_8b.Thm_syracuse_descent_after_256_bits
import Theorems.hex_60.hex_47.Thm_collatz_smaller_predecessor_twentythree_steps_mod_19683
import Theorems.hex_9e.hex_e8.Thm_collatz_reaches_syracuse_iterate
import Theorems.hex_2e.hex_9d.Thm_collatz_iterate_pos
import Theorems.hex_e5.hex_78.Thm_collatz_27_mod32_escaping_residual_after_certified_mergers

set_option maxRecDepth 16384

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
    (hcert : syracuseAffineCertificate 256 (n % 2 ^ 256) = false) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by
  classical
  by_cases hternary : n % 19683 ∈ ([154, 433, 1384, 1663, 2134, 2548, 3268, 3364,
      3970, 4249, 4498, 4816, 5671, 5815, 6382, 6517,
      6805, 7516, 8227, 8650, 9352, 11053, 11197, 12187,
      12898, 13312, 14032, 15013, 15580, 17146, 17281, 18376] : List ℕ)
  · obtain ⟨k, hkpos, hklt, hiter⟩ :=
      collatz_smaller_predecessor_twentythree_steps_mod_19683 n hternary
    exact ⟨k, 0, 23, hkpos, hklt, by simpa only [Function.iterate_zero_apply] using hiter.symm⟩
  by_cases hbinary : ∃ bits residue steps : ℕ,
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
      n % 2 ^ bits = residue
  · obtain ⟨bits, residue, steps, hrow, hmod⟩ := hbinary
    have hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 1358954496) hlarge
    have hodd : ¬ Even n := by
      rintro ⟨q, hq⟩
      omega
    have hdrop := (syracuse_descent_after_256_bits n bits residue steps hrow hmod).2.2
    obtain ⟨m, hm⟩ := collatz_reaches_syracuse_iterate n hodd steps
    refine ⟨collatzStep^[m] n, m, 0, collatz_iterate_pos m n hn, ?_, ?_⟩
    · rwa [hm]
    · exact (Function.iterate_zero_apply collatzStep _).symm
  exact collatz_27_mod32_escaping_residual_after_certified_mergers
    n T hlarge hclass hmod9 hpreimage h81 h9216 havoid hescape hfloor hT hsearch hcount hcert hternary hbinary

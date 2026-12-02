-- Prove2me | solution 1 for SetMultCost.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:44:42.867164+00:00
-- url     : https://prove2.me/submissions/351a175c-afa7-42c2-ba47-100bda87be7d

import Mathlib
import Definitions.hex_09.hex_66.Def_SetMultCost_cfDen
import Definitions.hex_f7.hex_2a.Def_SetMultCost_fibF
import Definitions.hex_cb.hex_82.Def_SetMultCost_alphaTildeDigits

section
namespace SetMultCost
namespace Dev.L72

theorem fib_ge (k : ℕ) : 1 ≤ fibF k := by
  unfold fibF; exact Nat.fib_pos.mpr (by omega)

theorem fib_ge2 (k : ℕ) : 2 ≤ fibF (k + 2) := by
  have : fibF 2 ≤ fibF (k + 2) := by
    unfold fibF; exact Nat.fib_mono (by omega)
  have h2 : fibF 2 = 2 := by decide
  omega

theorem fib_add (k : ℕ) : fibF (k + 2) = fibF k + fibF (k + 1) := by
  unfold fibF; rw [show k + 2 + 1 = (k + 1) + 2 by ring, Nat.fib_add_two]

theorem inv (M c : ℕ) (hm : 2 ≤ M) (hc : 1 ≤ c) (n : ℕ) :
    let K : ℤ := 2 * (c : ℤ) + 1
    let P : ℕ → ℤ := fun k => (M : ℤ) ^ fibF k
    let q := cfDen (alphaTildeDigits M c)
    (M : ℤ) * q (n + 3) ≤ 2 * K * P (n + 2) ∧ K * P (n + 2) ≤ (M : ℤ) * q (n + 3) ∧
    (M : ℤ) * q (n + 4) + 4 * K ≤ 2 * K * P (n + 3) ∧ K * P (n + 3) ≤ (M : ℤ) * q (n + 4) := by
  intro K P q
  have hM : (2 : ℤ) ≤ M := by exact_mod_cast hm
  have hK : (3 : ℤ) ≤ K := by simp only [K]; have : (1:ℤ) ≤ c := by exact_mod_cast hc
                              omega
  induction n with
  | zero =>
    have e2 : q 2 = K := by simp [q, cfDen, alphaTildeDigits, K]
    have e3 : q 3 = M * K + 1 := by
      simp [q, cfDen, alphaTildeDigits, K, fibF] at e2 ⊢
    have e4 : q 4 = M * (M * K + 1) + K := by
      have : q 4 = (alphaTildeDigits M c 4) * q 3 + q 2 := rfl
      rw [this, e3, e2]; simp [alphaTildeDigits, fibF]
    have p2 : P 2 = M ^ 2 := by simp [P, fibF]; rw [show Nat.fib 3 = 2 by decide]
    have p3 : P 3 = M ^ 3 := by simp [P, fibF]; rw [show Nat.fib 4 = 3 by decide]
    simp only [zero_add]
    rw [e3, e4, p2, p3]
    have hKM : (0:ℤ) ≤ K * M := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_le_mul hK hM (by norm_num) (by linarith : (0:ℤ) ≤ K), mul_pos (by linarith : (0:ℤ) < K) (by linarith : (0:ℤ) < M), mul_nonneg (by linarith : (0:ℤ) ≤ K - 3) (by linarith : (0:ℤ) ≤ (M:ℤ) - 2), mul_nonneg (mul_nonneg (by linarith : (0:ℤ) ≤ K - 3) (by linarith : (0:ℤ) ≤ (M:ℤ) - 2)) (by linarith : (0:ℤ) ≤ M)]
  | succ n ih =>
    obtain ⟨hA, hC, hB, hD⟩ := ih
    have hq : q (n + 1 + 4) = P (n + 2) * q (n + 4) + q (n + 3) := by
      rfl
    have hP : P (n + 1 + 3) = P (n + 2) * P (n + 3) := by
      simp only [P]; rw [← pow_add]; congr 1
      rw [show n + 1 + 3 = (n + 2) + 2 by ring, fib_add]
    have hP2 : (2 : ℤ) ≤ P (n + 2) := by
      simp only [P]
      calc (2:ℤ) ≤ M := hM
        _ ≤ (M:ℤ) ^ fibF (n + 2) := le_self_pow₀ (by linarith) (by have := fib_ge2 n; omega)
    have hPp : (0:ℤ) ≤ P (n + 2) := by linarith
    have hqpos : 0 ≤ q (n + 3) := by nlinarith [mul_pos (by linarith : (0:ℤ) < K) (by linarith : (0:ℤ) < P (n+2))]
    have hP3 : (1:ℤ) ≤ P (n + 3) := by
      simp only [P]; exact one_le_pow₀ (by linarith)
    have hq4 : 0 ≤ q (n + 4) := by nlinarith [mul_pos (by linarith : (0:ℤ) < K) (by linarith : (0:ℤ) < P (n+2)), mul_pos (by linarith : (0:ℤ) < K) (by linarith : (0:ℤ) < P (n+3))]
    have hA' : (M:ℤ) * q (n + 4) ≤ 2 * K * P (n + 3) := by linarith
    have hC' : K * P (n + 3) ≤ (M:ℤ) * q (n + 4) := hD
    have s : n + 1 + 3 = n + 4 := rfl
    have s2 : n + 1 + 2 = n + 3 := rfl
    rw [s, s2]
    refine ⟨hA', hC', ?_, ?_⟩
    · rw [hq, hP]
      have := mul_le_mul_of_nonneg_left hB hPp
      have h2 := mul_le_mul_of_nonneg_left hA hPp
      nlinarith
    · rw [hq, hP]
      have := mul_le_mul_of_nonneg_left hD hPp
      nlinarith

end Dev.L72

theorem chk_lemma_7_2 (m c t : ℕ) (hm : 2 ≤ m) (hc : 1 ≤ c) (ht : 3 ≤ t) :
    (2 * (c : ℤ) + 1) * (m : ℤ) ^ (fibF (t - 1) - 1) ≤ cfDen (alphaTildeDigits m c) t ∧
    cfDen (alphaTildeDigits m c) t ≤ 2 * ((2 * (c : ℤ) + 1) * (m : ℤ) ^ (fibF (t - 1) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 3 := ⟨t - 3, by omega⟩
  obtain ⟨hA, hC, -, -⟩ := Dev.L72.inv m c hm hc n
  have hM : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
  have e : fibF (n + 3 - 1) = (fibF (n + 2) - 1) + 1 := by
    have := Dev.L72.fib_ge (n + 2); simp only [show n + 3 - 1 = n + 2 from rfl]; omega
  have hp : (m : ℤ) ^ fibF (n + 2) = m * (m : ℤ) ^ (fibF (n + 2) - 1) := by
    rw [← pow_succ']; congr 1
  simp only [show n + 3 - 1 = n + 2 from rfl]
  simp only [hp] at hA hC
  constructor
  · refine le_of_mul_le_mul_left ?_ hM; linarith
  · refine le_of_mul_le_mul_left ?_ hM; linarith

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_lemma_7_2 := @SetMultCost.chk_lemma_7_2

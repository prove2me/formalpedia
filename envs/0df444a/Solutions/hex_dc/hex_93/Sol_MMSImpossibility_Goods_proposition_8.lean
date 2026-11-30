-- Prove2me | solution 1 for MMSImpossibility.Goods.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:13:06.884763+00:00
-- url     : https://prove2.me/submissions/725e000a-5eaa-4077-b12f-05d7f2ecadf7

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance
import Definitions.hex_6c.hex_4e.Def_MMSImpossibility_Goods_Base
import Theorems.hex_a5.hex_e2.Thm_MMSImpossibility_Goods_label_sets
import Theorems.hex_aa.hex_6d.Thm_MMSImpossibility_Goods_pq_structure
import Theorems.hex_f1.hex_fe.Thm_MMSImpossibility_Goods_final_distance

open MMSImpossibility.Goods

theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) (σ : Fin n → (Fin (kOf n) → Fin 2))
    (hσ : ∀ i, σ i ∈ balancedWords (kOf n))
    (hdist : ∀ i j, i ≠ j → kOf n ≤ 4 * hammingDist (σ i) (σ j))
    (A : Fin (n + 5 * kOf n) → Fin n) :
    ∃ i, valuation n σ i (bundle A i) < mu (kOf n) - (kOf n : ℝ) / 24 := by
  by_contra hcon
  push Not at hcon
  have hA : ∀ i, mu (kOf n) - ell (kOf n) ≤ valuation n σ i (bundle A i) := hcon
  have hclog : 16 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow 2 16 (by norm_num)] at this
  have hk : 128 ≤ kOf n := by unfold kOf; omega
  have hinj : Function.Injective σ := by
    intro i j h
    by_contra hij
    have := hdist i j hij
    rw [h, hammingDist_self] at this
    omega
  have hn2 : 2 * kOf n + 2 ≤ n := by
    have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    have h2 : 2 ^ (Nat.clog 2 n - 1) < n := by
      have := Nat.clog_le_iff_le_pow (b := 2) (x := n) (y := Nat.clog 2 n - 1) (by norm_num)
      by_contra hc
      push Not at hc
      have := this.2 hc
      omega
    have h3 : 16 * Nat.clog 2 n + 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by
      obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 n = c + 16 := ⟨Nat.clog 2 n - 16, by omega⟩
      rw [hc, show c + 16 - 1 = c + 15 by omega]
      clear hc h1 h2
      induction c with
      | zero => norm_num
      | succ c ih => rw [pow_succ]; omega
    unfold kOf; omega
  obtain ⟨p, hp⟩ := Base.exists_decode_eq n (kOf n) hn2 Good.P trivial
  obtain ⟨q, hq⟩ := Base.exists_decode_eq n (kOf n) hn2 Good.Q trivial
  have hpq := (pq_structure n hn σ hσ hinj A hA p q hp hq).1
  have hfd := final_distance n hn σ hσ hinj A hA p q hp hq
  simp only at hfd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfd
  have hlow := (label_sets n hn).2.2 (Finset.univ.image σ)
    (fun a ha => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact hσ i)
    (by
      intro a ha b hb hab
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      exact hdist i j (fun h => hab (h ▸ rfl)))
    (σ (A q)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (σ (A p)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun h => hpq (hinj h).symm)
  linarith

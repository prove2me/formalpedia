-- Prove2me | solution 1 for Erdos528.root_b_le_connectiveConstant
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:34:41.799482+00:00
-- url     : https://prove2.me/submissions/4fb9d757-bf20-4508-8d5c-9507a4167f26

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic
import Theorems.hex_46.hex_28.Thm_Erdos528_b_supermul

section
open Finset Filter Topology

namespace Erdos528

variable {k : ℕ}

section Cut

variable {m n : ℕ}

end Cut

lemma u_nonneg (hk : 1 ≤ k) (n : ℕ) : 0 ≤ u k n :=
  Real.log_nonneg (by exact_mod_cast one_le_f n hk)

lemma bddBelow_u (hk : 1 ≤ k) : BddBelow (Set.range fun n : ℕ => u k n / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (u_nonneg hk n) n.cast_nonneg⟩

lemma root_eq_exp (hk : 1 ≤ k) (n : ℕ) :
    (f n k : ℝ) ^ (1 / (n : ℝ)) = Real.exp (u k n / n) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast one_le_f n hk), u, mul_one_div]

lemma tendsto_exp_lim (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.exp (u_subadditive hk).lim)) := by
  simp_rw [root_eq_exp hk]
  exact (Real.continuous_exp.tendsto _).comp ((u_subadditive hk).tendsto_lim (bddBelow_u hk))

lemma connectiveConstant_eq (hk : 1 ≤ k) :
    connectiveConstant k = Real.exp (u_subadditive hk).lim :=
  (tendsto_exp_lim hk).limUnder_eq

/-- **Hammersley–Morton.** The limit `C_k = lim_{n → ∞} f(n, k)^{1/n}` exists. -/
theorem tendsto_connectiveConstant (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (connectiveConstant k)) := by
  rw [connectiveConstant_eq hk]
  exact tendsto_exp_lim hk

section Bridges

lemma b_pow_le (i : Fin k) (n m : ℕ) : b i n ^ m ≤ b i (n * m) := by
  induction m with
  | zero =>
    calc b i n ^ 0 = 1 := pow_zero _
      _ ≤ b i 0 := by
        apply card_pos.2
        refine ⟨fun j => j.elim0, ?_⟩
        simp only [bridges, mem_filter, mem_univ, true_and]
        refine ⟨fun a ha c hc _ => by omega, fun j hj hj0 => by omega⟩
      _ = b i (n * 0) := by rw [mul_zero]
  | succ m ih =>
    calc b i n ^ (m + 1) = b i n ^ m * b i n := pow_succ _ _
      _ ≤ b i (n * m) * b i n := Nat.mul_le_mul_right _ ih
      _ ≤ b i (n * m + n) := b_supermul i _ _
      _ = b i (n * (m + 1)) := by ring_nf

lemma b_le_f (i : Fin k) (n : ℕ) : b i n ≤ f n k :=
  card_le_card fun w hw => by
    simp only [bridges, saws, mem_filter, mem_univ, true_and] at hw ⊢
    exact hw.1

end Bridges

end Erdos528
end

open Finset Filter Topology
open Erdos528
variable {k : ℕ}
theorem solution (hk : 1 ≤ k) (i : Fin k) {n : ℕ} (hn : n ≠ 0) :
    (b i n : ℝ) ^ (1 / (n : ℝ)) ≤ connectiveConstant k := by
  have hsub : Tendsto (fun m : ℕ => n * (m + 1)) atTop atTop :=
    (tendsto_add_atTop_nat 1).const_mul_atTop' (Nat.pos_of_ne_zero hn)
  refine ge_of_tendsto ((tendsto_connectiveConstant hk).comp hsub) (Eventually.of_forall ?_)
  intro m
  simp only [Function.comp]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm' : (0 : ℝ) < m + 1 := by positivity
  calc (b i n : ℝ) ^ (1 / (n : ℝ)) = ((b i n : ℝ) ^ (m + 1)) ^ (1 / ((n * (m + 1) : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; field_simp
    _ ≤ (f (n * (m + 1)) k : ℝ) ^ (1 / ((n * (m + 1) : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast (b_pow_le i n (m + 1)).trans (b_le_f i _)

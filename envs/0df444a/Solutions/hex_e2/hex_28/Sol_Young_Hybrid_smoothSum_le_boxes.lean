-- Prove2me | solution 1 for Young.Hybrid.smoothSum_le_boxes
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:41.917559+00:00
-- url     : https://prove2.me/submissions/e1b7e8cc-f468-419e-8b9f-2847a4ad4453

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_f6.hex_dd.Thm_Young_Hybrid_integrable_smoothG
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Mathlib

/-!
# Dyadic boxes (blueprint, Prop. 5.5, reduction 2)

Splitting `α = Σ_{a,b} α_{a,b}` by `p₁ ∈ [2^a, 2^{a+1})` and `p₂ ∈ [2^b, 2^{b+1})`, the smooth sum
satisfies `S(α) ≤ (L+1)² Σ_{a,b} S(α_{a,b})` (Cauchy–Schwarz), with `L = ⌊log₂ N⌋`.
-/

open Finset MeasureTheory

namespace Young.Hybrid



theorem log_lt_of_lt_pow {L n : ℕ} (hn : 1 ≤ n) (hnL : n < 2 ^ (L + 1)) : Nat.log 2 n < L + 1 := by
  rcases Nat.lt_or_ge (Nat.log 2 n) (L + 1) with h | h
  · exact h
  · exact absurd ((Nat.pow_le_pow_right (by norm_num) h).trans (Nat.pow_log_le_self 2 (by omega)))
      (by omega)

theorem sum_sum_box {M : Type*} [AddCommMonoid M] {L : ℕ} (F : ℕ → ℕ → M) {p : ℕ × ℕ}
    (h1 : 1 ≤ p.1) (h1' : p.1 < 2 ^ (L + 1)) (h2 : 1 ≤ p.2) (h2' : p.2 < 2 ^ (L + 1))
    (hF : ∀ a b, (a ≠ Nat.log 2 p.1 ∨ b ≠ Nat.log 2 p.2) → F a b = 0) :
    ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1), F a b = F (Nat.log 2 p.1) (Nat.log 2 p.2) := by
  rw [sum_eq_single (Nat.log 2 p.1), sum_eq_single (Nat.log 2 p.2)]
  · exact fun b _ hb ↦ hF _ _ (Or.inr hb)
  · exact fun h ↦ absurd (mem_range.2 (log_lt_of_lt_pow h2 h2')) h
  · exact fun a _ ha ↦ sum_eq_zero fun b _ ↦ hF _ _ (Or.inl ha)
  · exact fun h ↦ absurd (mem_range.2 (log_lt_of_lt_pow h1 h1')) h

theorem boxCut_eq_zero_of {a b : ℕ} (α : ℕ × ℕ → ℂ) {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2)
    (h : a ≠ Nat.log 2 p.1 ∨ b ≠ Nat.log 2 p.2) : boxCut a b α p = 0 := by
  unfold boxCut
  rw [if_neg]
  rintro ⟨ha1, ha2, hb1, hb2⟩
  rcases h with h | h
  · exact h (Nat.log_eq_of_pow_le_of_lt_pow ha1 ha2).symm
  · exact h (Nat.log_eq_of_pow_le_of_lt_pow hb1 hb2).symm

theorem boxCut_log (α : ℕ × ℕ → ℂ) {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) :
    boxCut (Nat.log 2 p.1) (Nat.log 2 p.2) α p = α p := by
  unfold boxCut
  rw [if_pos ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _,
    Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩]

theorem sum_boxCut_eq {L : ℕ} (α : ℕ × ℕ → ℂ) {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h1' : p.1 < 2 ^ (L + 1))
    (h2 : 1 ≤ p.2) (h2' : p.2 < 2 ^ (L + 1)) :
    ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1), boxCut a b α p = α p := by
  rw [sum_sum_box (fun a b ↦ boxCut a b α p) h1 h1' h2 h2' fun a b h ↦ boxCut_eq_zero_of α h1 h2 h,
    boxCut_log α h1 h2]

theorem lt_pow_log_floor {N : ℝ} {p : ℕ × ℕ} (hp : p ∈ pairs N) :
    p.1 < 2 ^ (Nat.log 2 ⌊N⌋₊ + 1) ∧ p.2 < 2 ^ (Nat.log 2 ⌊N⌋₊ + 1) := by
  unfold pairs at hp
  rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hp
  exact ⟨lt_of_le_of_lt hp.1.1.2 (Nat.lt_pow_succ_log_self (by norm_num) _),
    lt_of_le_of_lt hp.1.2.2 (Nat.lt_pow_succ_log_self (by norm_num) _)⟩



open scoped Classical in
theorem smoothG_le_boxes (w : YWeight) {Q T N : ℝ} {k : ℕ} (α : ℕ × ℕ → ℂ) (t : ℝ) :
    smoothG w Q k T N α t ≤
      (#(range (Nat.log 2 ⌊N⌋₊ + 1) ×ˢ range (Nat.log 2 ⌊N⌋₊ + 1)) : ℝ) *
        ∑ ab ∈ range (Nat.log 2 ⌊N⌋₊ + 1) ×ˢ range (Nat.log 2 ⌊N⌋₊ + 1),
          smoothG w Q k T N (boxCut ab.1 ab.2 α) t := by
  set R := range (Nat.log 2 ⌊N⌋₊ + 1) ×ˢ range (Nat.log 2 ⌊N⌋₊ + 1) with hR
  have hexch : ∑ ab ∈ R, smoothG w Q k T N (boxCut ab.1 ab.2 α) t =
      w.w (|t| / T) * ∑ q ∈ moduliW Q, w.w (q / Q) *
        ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
          ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) *
            ∑ ab ∈ R, ‖∑ p ∈ pairs N, boxCut ab.1 ab.2 α p * lam1 ψ t p‖ ^ 2 := by
    unfold smoothG
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun ψ _ ↦ ?_
    rw [← mul_sum]
  rw [hexch]
  unfold smoothG
  conv_rhs => rw [mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ ↦ ?_) (w.nonneg _)
  conv_rhs => rw [mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ψ _ ↦ ?_) (w.nonneg _)
  conv_rhs => rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsplit : ∑ p ∈ pairs N, α p * lam1 ψ t p =
      ∑ ab ∈ R, ∑ p ∈ pairs N, boxCut ab.1 ab.2 α p * lam1 ψ t p := by
    rw [sum_comm]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨h1, h2, -⟩ := mem_pairs hp
    obtain ⟨h1', h2'⟩ := lt_pow_log_floor hp
    rw [← sum_mul, hR, sum_product, sum_boxCut_eq α h1 h1' h2 h2']
  rw [hsplit]
  calc ‖∑ ab ∈ R, ∑ p ∈ pairs N, boxCut ab.1 ab.2 α p * lam1 ψ t p‖ ^ 2
      ≤ (∑ ab ∈ R, ‖∑ p ∈ pairs N, boxCut ab.1 ab.2 α p * lam1 ψ t p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq



end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

/-- **Cauchy–Schwarz over dyadic boxes.** -/
theorem solution (w : YWeight) {Q T N : ℝ} {k : ℕ} (hT : 0 < T) (α : ℕ × ℕ → ℂ) :
    smoothSum w Q k T N α ≤ ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
      ∑ a ∈ range (Nat.log 2 ⌊N⌋₊ + 1), ∑ b ∈ range (Nat.log 2 ⌊N⌋₊ + 1),
        smoothSum w Q k T N (boxCut a b α) := by
  have hcard : (#(range (Nat.log 2 ⌊N⌋₊ + 1) ×ˢ range (Nat.log 2 ⌊N⌋₊ + 1)) : ℝ) =
      ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
    rw [card_product, card_range]; push_cast; ring
  rw [← sum_product' (f := fun a b ↦ smoothSum w Q k T N (boxCut a b α)), ← hcard]
  unfold smoothSum
  rw [← integral_finsetSum _ fun ab _ ↦ integrable_smoothG w hT _, ← integral_const_mul]
  exact integral_mono (integrable_smoothG w hT α)
    ((integrable_finsetSum _ fun ab _ ↦ integrable_smoothG w hT _).const_mul _)
    fun t ↦ by simpa only [Finset.sum_apply] using smoothG_le_boxes w α t

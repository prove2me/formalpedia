-- Prove2me | solution 1 for DeepQOperator.eq_48
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:41:12.196362+00:00
-- url     : https://prove2.me/submissions/4dcfcdf6-5d80-4f31-a963-664991e0f07b

import Mathlib
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family
import Definitions.hex_c3.hex_7d.Def_DeepQOperator_Quantizer

open Finset

namespace Sol_DQ_eq_48
open DeepQOperator

lemma fold_lip {ι : Type*} [DecidableEq ι] (J : Finset ι) (c δ : ℝ) (hδ : 0 ≤ δ) (f g : ι → ℝ)
    (h : ∀ i ∈ J, |f i - g i| ≤ δ) : |J.fold max c f - J.fold max c g| ≤ δ := by
  induction J using Finset.induction_on with
  | empty => simp [hδ]
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha]
    refine le_trans (abs_max_sub_max_le_max _ _ _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self _ _)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma q_err (d : ℕ) (hd : 1 ≤ d) (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |qRound d x - x| ≤ (2 : ℝ) ^ (-(d : ℤ)) := by
  set y : ℝ := (2 : ℝ) ^ (d - 1) * (x + 1) with hy
  have h2d : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ (d - 1) := by positivity
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  have hyt : y ≤ 2 ^ (d - 1) * 2 := by rw [hy]; nlinarith
  have hfl0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
  have hcast : ((Int.toNat ⌊y⌋ : ℕ) : ℝ) = (⌊y⌋ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
  -- j ≤ y ≤ j + 1
  have hj : ((jEnc d x : ℕ) : ℝ) ≤ y ∧ y ≤ (jEnc d x : ℝ) + 1 := by
    unfold jEnc
    rw [← hy]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rcases le_total (2 ^ d - 1) (Int.toNat ⌊y⌋) with hle | hle
    · rw [min_eq_left hle]
      have : ((2 ^ d - 1 : ℕ) : ℝ) = 2 ^ d - 1 := by
        rw [Nat.cast_sub h1]; simp
      rw [this]
      have hle' : ((2 ^ d - 1 : ℕ) : ℝ) ≤ (Int.toNat ⌊y⌋ : ℝ) := by exact_mod_cast hle
      rw [this, hcast] at hle'
      constructor
      · linarith [Int.floor_le y]
      · linarith
    · rw [min_eq_right hle, hcast]
      exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
  unfold qRound recon
  have key : -1 + (2 * (jEnc d x : ℝ) + 1) / 2 ^ d - x
      = ((jEnc d x : ℝ) + 1 / 2 - y) / 2 ^ (d - 1) := by
    rw [hy, h2d]; field_simp; ring
  rw [key, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, zpow_neg, zpow_natCast, h2d]
  rw [abs_le]
  have : (2 * 2 ^ (d - 1) : ℝ)⁻¹ * 2 ^ (d - 1) = 1 / 2 := by field_simp
  rw [this]
  constructor <;> linarith [hj.1, hj.2]

lemma walsh_abs (r i : ℕ) (v : Fin (2 ^ r)) : |walsh r i v| = 1 := by
  unfold walsh; simp

lemma bScore_abs (m : ℕ) (i : Fin m) (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) :
    |bScore m i θ| ≤ 1 / 2 := by
  unfold bScore
  have hn : (0 : ℝ) < (nn m : ℝ) := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (nn m : ℝ)), div_le_iff₀ (by positivity)]
  calc |∑ v : Addr m, walsh (rr m) i v * θ (Sum.inl v)|
      ≤ ∑ v : Addr m, |walsh (rr m) i v * θ (Sum.inl v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Addr m, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro v _
        rw [abs_mul, walsh_abs, one_mul, abs_le]
        exact ⟨(hθ.1 v).1, (hθ.1 v).2⟩
    _ = 1 / 2 * (2 * (nn m : ℝ)) := by simp

end Sol_DQ_eq_48

open Finset in
open DeepQOperator in
theorem solution (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) (v : ℕ) (hv : 1 ≤ v) (J : Finset (Fin m))
    (hA : rowAOn m J θ = rowA m θ) (hB : rowBOn m J θ = rowB m θ) :
    |J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16) -
        rowA m θ| ≤ (1 + 1 / 16) * (2 : ℝ) ^ (-(v : ℤ)) ∧
    |J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ)) - rowB m θ| ≤ (2 : ℝ) ^ (-(v : ℤ)) ∧
    |γ * (J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16) -
          J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ)) - 1 / 32) - contrast m γ θ| ≤
      (33 / 16) * γ * (2 : ℝ) ^ (-(v : ℤ)) ∧
    (∀ ε : ℝ, 0 < ε → ⌈Real.logb 2 (8 * γ / ε)⌉ ≤ (v : ℤ) →
      (33 / 16) * γ * (2 : ℝ) ^ (-(v : ℤ)) ≤ 33 * ε / 128) ∧
    (∀ (θ' : Coord m → ℝ) (gt : ℝ), loss m γ (decide (0 ≤ gt)) θ' ≤ |contrast m γ θ' - gt|) := by
  have he : (0 : ℝ) ≤ (2 : ℝ) ^ (-(v : ℤ)) := by positivity
  have hb : ∀ i, |qRound v (bScore m i θ) - bScore m i θ| ≤ (2 : ℝ) ^ (-(v : ℤ)) := by
    intro i
    have := Sol_DQ_eq_48.bScore_abs m i θ hθ
    rw [abs_le] at this
    exact Sol_DQ_eq_48.q_err v hv _ (by linarith) (by linarith)
  have hz : ∀ i, |qRound v (θ (Sum.inr i)) - θ (Sum.inr i)| ≤ (2 : ℝ) ^ (-(v : ℤ)) := by
    intro i
    exact Sol_DQ_eq_48.q_err v hv _ (by linarith [(hθ.2 i).1]) (hθ.2 i).2
  have h1 : |J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16) -
        rowA m θ| ≤ (1 + 1 / 16) * (2 : ℝ) ^ (-(v : ℤ)) := by
    rw [← hA]; unfold rowAOn
    apply Sol_DQ_eq_48.fold_lip _ _ _ (by positivity)
    intro i _
    have e : qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16 - (bScore m i θ + θ (Sum.inr i) / 16)
      = (qRound v (bScore m i θ) - bScore m i θ) + (qRound v (θ (Sum.inr i)) - θ (Sum.inr i)) / 16 := by ring
    rw [e]
    calc _ ≤ |qRound v (bScore m i θ) - bScore m i θ| + |(qRound v (θ (Sum.inr i)) - θ (Sum.inr i)) / 16| :=
          abs_add_le _ _
      _ ≤ _ := by
          rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16)]
          linarith [hb i, hz i]
  have h2 : |J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ)) - rowB m θ| ≤ (2 : ℝ) ^ (-(v : ℤ)) := by
    rw [← hB]; unfold rowBOn
    exact Sol_DQ_eq_48.fold_lip _ _ _ he _ _ (fun i _ => hb i)
  have hc : ∀ θ', contrast m γ θ' = γ * (rowA m θ' - rowB m θ' - 1 / 32) := by
    intro θ'
    simp [contrast, tPlus, tMinus, bellmanScore, rows, Fin.sum_univ_three]; ring
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [hc, ← mul_sub, abs_mul, abs_of_pos hγ0]
    have e : ∀ a b c d : ℝ, a - b - 1 / 32 - (c - d - 1 / 32) = (a - c) - (b - d) := by intros; ring
    rw [e]
    have := abs_sub _ _ |>.trans (add_le_add h1 h2)
    calc γ * |_| ≤ γ * ((1 + 1 / 16) * (2 : ℝ) ^ (-(v : ℤ)) + (2 : ℝ) ^ (-(v : ℤ))) :=
          mul_le_mul_of_nonneg_left this hγ0.le
      _ = _ := by ring
  · intro ε hε hv'
    have hpos : 0 < 8 * γ / ε := by positivity
    have hlog : Real.logb 2 (8 * γ / ε) ≤ (v : ℝ) := by
      have := (Int.le_ceil (Real.logb 2 (8 * γ / ε))).trans (by exact_mod_cast hv' : ((⌈Real.logb 2 (8 * γ / ε)⌉ : ℤ) : ℝ) ≤ ((v : ℤ) : ℝ))
      simpa using this
    have h8 : 8 * γ / ε ≤ (2 : ℝ) ^ v := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hpos] at hlog
      simpa using hlog
    have hp : (0 : ℝ) < 2 ^ v := by positivity
    rw [zpow_neg, zpow_natCast]
    rw [div_le_iff₀ hε] at h8
    have : γ * ((2 : ℝ) ^ v)⁻¹ ≤ ε / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hp]; linarith
    nlinarith
  · intro θ' gt
    unfold loss actScore
    have hc' := hc θ'
    unfold contrast at hc' ⊢
    by_cases h : 0 ≤ gt
    · simp only [h, decide_true, if_true]
      rcases le_total (tPlus m γ θ') (tMinus m γ θ') with h' | h'
      · rw [max_eq_right h']; exact le_trans (by linarith) (neg_le_abs _)
      · rw [max_eq_left h']; simp
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      rcases le_total (tPlus m γ θ') (tMinus m γ θ') with h' | h'
      · rw [max_eq_right h']; simp
      · rw [max_eq_left h']; exact le_trans (by linarith) (le_abs_self _)

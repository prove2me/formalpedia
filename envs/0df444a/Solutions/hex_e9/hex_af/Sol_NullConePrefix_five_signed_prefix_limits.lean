-- Prove2me | solution 1 for NullConePrefix.five_signed_prefix_limits
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:42:11.795395+00:00
-- url     : https://prove2.me/submissions/1fd60a6c-6405-47c0-923e-4087c868cf27

import Definitions.hex_3e.hex_b3.Def_NullConeWeightedSwap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic
import Theorems.hex_96.hex_95.Thm_NullCone_WeightedSwap_signed_amplitude_eq_overlap

open Filter Finset NullCone.WeightedSwap
open scoped Topology

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis (ℕ ⊕ ℕ) ℂ H) (w : ℝ) (z : ℂ) (hw : 0 < w) (hz : z.re < 1) :
    let amp := fun (m k : ℕ) => signedAmplitude w w z (range m) (range (k+1))
    let D := w * referenceResponse w w z
    (∀ f : ℕ → ℕ, (∀ k, k+1 ≤ f k) → ∀ x : H,
      Tendsto (fun k => ∑ i ∈ prefixCut (f k) (k+1), b.repr x i • b i) atTop (𝓝 x)) ∧
    0 < D ∧
    (∀ k : ℕ, amp (k+1) k = D*((k:ℝ)+1) ∧
      amp (3*k+1) k = D ∧ amp (3*k+3) k = 0 ∧ amp (3*k+5) k = -D ∧
      amp (7*(k+1)) k = -(2*D)*((k:ℝ)+1)) ∧
    Tendsto (fun k : ℕ => amp (k+1) k) atTop atTop ∧
    Tendsto (fun k : ℕ => amp (3*k+1) k) atTop (𝓝 D) ∧
    Tendsto (fun k : ℕ => amp (3*k+3) k) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => amp (3*k+5) k) atTop (𝓝 (-D)) ∧
    Tendsto (fun k : ℕ => amp (7*(k+1)) k) atTop atBot := by
  intro amp D
  have hD : 0 < D := by
    dsimp [D]
    rw [(signed_amplitude_eq_overlap w w z (range 1) (range 1) hw hw).1]
    exact mul_pos hw (div_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (Real.sqrt_pos.mpr hw)) (Real.sqrt_pos.mpr hw)) (sub_pos.mpr hz)) (add_pos hw hw))
  have value (m k : ℕ) (hm : k+1 ≤ m) : amp m k = D*(3*((k:ℝ)+1)-(m:ℝ))/2 := by
    dsimp [amp,D]
    rw [(signed_amplitude_eq_overlap w w z (range m) (range (k+1)) hw hw).2,
      inter_eq_right.mpr (range_mono hm)]
    simp only [card_range,Nat.cast_add,Nat.cast_one]
    ring
  have stages (k : ℕ) :
      amp (k+1) k = D*((k:ℝ)+1) ∧ amp (3*k+1) k = D ∧ amp (3*k+3) k = 0 ∧
        amp (3*k+5) k = -D ∧ amp (7*(k+1)) k = -(2*D)*((k:ℝ)+1) := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [value _ _ (by omega)] <;> push_cast <;> ring
  have tends : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨?_,hD,stages,?_,?_,?_,?_,?_⟩
  · intro f hf x
    apply (b.hasSum_repr x).comp
    apply tendsto_atTop.2
    intro S
    induction S using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ => empty_subset _
    | insert i S _ ih =>
      have hi : ∀ᶠ k : ℕ in atTop, i ∈ prefixCut (f k) (k+1) := by
        cases i with
        | inl j =>
          filter_upwards [eventually_ge_atTop j] with k hk
          exact inl_mem_disjSum.mpr (mem_range.mpr (by have := hf k; omega))
        | inr j =>
          filter_upwards [eventually_ge_atTop j] with k hk
          exact inr_mem_disjSum.mpr (mem_range.mpr (by omega))
      filter_upwards [hi,ih] with k hi hS
      exact insert_subset_iff.mpr ⟨hi,hS⟩
  · simpa only [fun k => (stages k).1] using tends.const_mul_atTop hD
  · simp_rw [fun k => (stages k).2.1]
    exact tendsto_const_nhds
  · simp_rw [fun k => (stages k).2.2.1]
    exact tendsto_const_nhds
  · simp_rw [fun k => (stages k).2.2.2.1]
    exact tendsto_const_nhds
  · simpa only [fun k => (stages k).2.2.2.2] using tends.const_mul_atTop_of_neg (show -(2*D) < 0 by linarith)

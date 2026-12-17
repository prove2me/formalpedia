-- Prove2me | solution 1 for OracleDistill.corollary_12_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:05:43.754646+00:00
-- url     : https://prove2.me/submissions/69ddf4a0-9f4f-41d6-b469-8b98601abaf3

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Theorems.hex_03.hex_1e.Thm_OracleDistill_lemma_12

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace A8C121

/-- With threshold `w* = 1` and no response errors, every nonzero hit pattern decodes `f(x)`. -/
lemma respVec_one {n m L : ℕ} (f : Bits n → Bits m) (x : Bits n) (h : Fin L → Bool)
    (hh : ∃ l, h l = true) : respVec 1 f x 0 h = f x := by
  funext j
  unfold respVec branchCount
  obtain ⟨l, hl⟩ := hh
  have h0 : ∀ l', (0 : Fin L → Bits m) l' j = false := fun _ => rfl
  simp only [h0, Bool.false_xor]
  cases hf : f x j
  · simp
  · have hpos : 1 ≤ (Finset.univ.filter (fun l' => h l' = true)).card :=
      Finset.card_pos.mpr ⟨l, by simp [hl]⟩
    simp only [decide_eq_true_eq, and_true]
    exact_mod_cast hpos

lemma mismatch_le {n m L : ℕ} (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (f : Bits n → Bits m)
    (x : Bits n) : mismatchProb (L := L) η 1 f x 0 ≤ (1 - η) ^ L := by
  unfold mismatchProb
  rw [Finset.sum_eq_single (fun _ => false)]
  · unfold hitProb
    have hw : weight (fun _ : Fin L => false) = 0 := by simp [weight]
    split_ifs
    · rw [hw]
      simp
    · have : (0 : ℝ) ≤ 1 - η := by linarith
      positivity
  · intro h _ hne
    have hh : ∃ l, h l = true := by
      by_contra hc
      push_neg at hc
      apply hne
      funext l
      simpa using hc l
    rw [if_neg (not_not.mpr (respVec_one f x h hh))]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end A8C121

open A8C121 in
/-- **Corollary 12.1** (Aggregation error without response errors; arXiv:2609.31596v1,
Corollary 12.1, p. 40). Set the threshold to `w* = 1`. Then for all `x, y, f`, the aggregation error
with `τ = 0` satisfies `ϵ_agg(x, y; f, 0) ≤ 2(1 − η)^{L/2} ≤ 2e^{−ηL/2}` (B40). -/
theorem solution {n m : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (L : ℕ)
    (f : Bits n → Bits m) (x : Bits n) (y : Bits m) :
    epsAgg Θs L 1 f x y 0 ≤ 2 * (1 - matchedPower Θs) ^ ((L : ℝ) / 2) ∧
      2 * (1 - matchedPower Θs) ^ ((L : ℝ) / 2) ≤ 2 * Real.exp (-(matchedPower Θs * L / 2)) := by
  have hη0 : 0 ≤ matchedPower Θs := by unfold matchedPower; positivity
  have hη1 : matchedPower Θs ≤ 1 := by
    unfold matchedPower
    rw [← hΘ]
    exact Finset.single_le_sum (f := fun z => ‖Θs z‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ _)
  have h1η : 0 ≤ 1 - matchedPower Θs := by linarith
  constructor
  · calc epsAgg Θs L 1 f x y 0 ≤ 2 * Real.sqrt (mismatchProb (matchedPower Θs) 1 f x 0) :=
          lemma_12 Θs hΘ 1 f x y 0
      _ ≤ 2 * Real.sqrt ((1 - matchedPower Θs) ^ L) := by
          gcongr
          exact mismatch_le _ hη0 hη1 f x
      _ = 2 * (1 - matchedPower Θs) ^ ((L : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1η]
          congr 2
          ring
  · have hexp : 1 - matchedPower Θs ≤ Real.exp (-matchedPower Θs) := by
      linarith [Real.add_one_le_exp (-matchedPower Θs)]
    have h2 := Real.rpow_le_rpow h1η hexp (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2)
    rw [← Real.exp_mul] at h2
    calc 2 * (1 - matchedPower Θs) ^ ((L : ℝ) / 2)
        ≤ 2 * Real.exp (-matchedPower Θs * ((L : ℝ) / 2)) := by linarith
      _ = 2 * Real.exp (-(matchedPower Θs * L / 2)) := by
          congr 2
          ring

-- Prove2me | solution 1 for AgnosticTNS.Aux.C57.contraction_resource_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:00.654767+00:00
-- url     : https://prove2.me/submissions/cad0a823-5d25-4e7e-8b9d-da3cde3712bb

import Mathlib
import Theorems.hex_e9.hex_b0.Thm_AgnosticTNS_Aux_S5_lemma_5_5
import Definitions.hex_25.hex_e1.Def_AgnosticTNS_Supplement_aR
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr

namespace AgnosticTNS.Aux.C57pf
open AgnosticTNS AgnosticTNS.Supplement

lemma pow_clog_le (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) : d ^ Nat.clog d r ≤ d * r := by
  rcases Nat.lt_or_ge 1 r with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < d) h
    have hpos : 0 < Nat.clog d r := Nat.clog_pos (by omega) h
    calc d ^ Nat.clog d r = d * d ^ (Nat.clog d r).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
      _ ≤ d * r := Nat.mul_le_mul_left _ h1.le
  · have : r = 1 := by omega
    subst this
    simp [Nat.clog_one_right]; omega

/-- `d^{a_i} ≤ B^{|F_i| + |I_i|}` when `d ≤ B` and every child contributes `d^{q_j} ≤ B`. -/
lemma pow_aR_le {n : ℕ} (d B : ℕ) (Ls : LearningSequence n) (r : Fin Ls.L → ℕ) (i : Fin Ls.L)
    (hdB : d ≤ B) (hq : ∀ j ∈ Ls.I i, d ^ Nat.clog d (r j) ≤ B) :
    d ^ aR d Ls r i ≤ B ^ ((Ls.F i).card + (Ls.I i).card) := by
  unfold aR
  rw [pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left hdB _) ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hq

end AgnosticTNS.Aux.C57pf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.C57pf in
theorem solution {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 2 ≤ n) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hs : IsContractionSeq G steps) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ ∀ i,
      rr G χ Ls i ≤ χ ^ contrComplexity G steps ∧
      d ^ aR d Ls (rr G χ Ls) i ≤ d ^ 2 * χ ^ (2 * contrComplexity G steps) ∧
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤ d ^ 2 * χ ^ (3 * contrComplexity G steps) := by
  obtain ⟨Ls, hL, hIF, hcut⟩ := AgnosticTNS.Aux.S5.lemma_5_5 G hG hn steps hs
  set C := contrComplexity G steps
  have hχC : 1 ≤ χ ^ C := Nat.one_le_pow _ _ hχ
  have hr : ∀ i, rr G χ Ls i ≤ χ ^ C := fun i => pow_le_pow_right₀ hχ (hcut i)
  have hr1 : ∀ i, 1 ≤ rr G χ Ls i := fun i => Nat.one_le_pow _ _ hχ
  have ha : ∀ i, d ^ aR d Ls (rr G χ Ls) i ≤ d ^ 2 * χ ^ (2 * C) := by
    intro i
    have := pow_aR_le d (d * χ ^ C) Ls (rr G χ Ls) i (Nat.le_mul_of_pos_right _ hχC)
      (fun j _ => (pow_clog_le d _ hd (hr1 j)).trans (Nat.mul_le_mul_left _ (hr j)))
    rw [add_comm, hIF i, mul_pow, ← pow_mul, mul_comm C 2] at this
    exact this
  refine ⟨Ls, hL, fun i => ⟨hr i, ha i, ?_⟩⟩
  calc rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤ χ ^ C * (d ^ 2 * χ ^ (2 * C)) :=
        Nat.mul_le_mul (hr i) (ha i)
    _ = d ^ 2 * χ ^ (3 * C) := by ring

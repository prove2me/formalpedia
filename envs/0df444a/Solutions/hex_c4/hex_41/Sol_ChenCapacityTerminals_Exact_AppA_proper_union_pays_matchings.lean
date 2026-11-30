-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.proper_union_pays_matchings
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:56:52.960432+00:00
-- url     : https://prove2.me/submissions/51cffb60-09ff-4ff8-bdfe-93bfc7ea39e5

import Theorems.hex_3a.hex_b8.Thm_ChenCapacityTerminals_Exact_AppA_odd_shift_leaves_proper_union
import Theorems.hex_78.hex_f1.Thm_ChenCapacityTerminals_Exact_AppA_construction_numbers

set_option autoImplicit false

open ChenCapacityTerminals.Exact.AppA

open Finset in
theorem solution (a : ℕ) (I : Finset (ZMod (2 ^ a))) (hne : I.Nonempty) (hprop : ∃ x, x ∉ I)
    (b : ℕ) (z : ℕ → ℕ) :
    -- the offset-h matchings (b arcs of capacity b z_h from C_{i+h} into C_i, h = 2j+1 odd)
    -- entering a nonempty proper union of clusters cost at least b² W, W = Σ_h z_h ...
    (b ^ 2 * ((range 64).sum fun j => z (2 * j + 1)) ≤
      (range 64).sum fun j => I.sum fun i =>
        if i + ((2 * j + 1 : ℕ) : ZMod (2 ^ a)) ∉ I then b * (b * z (2 * j + 1)) else 0) ∧
    -- ... which, with the parameters of Proposition A.1, exceeds the optimum value λ = kA
    (∀ d A : ℕ, 128 ≤ 2 ^ a → d = 4 * 2 ^ a → b = d - 1 → (∀ h, z h = d + h) →
      A = b * ((range 64).sum fun j => d + (2 * j + 1)) - 64 →
      2 ^ a * A < (range 64).sum fun j => I.sum fun i =>
        if i + ((2 * j + 1 : ℕ) : ZMod (2 ^ a)) ∉ I then b * (b * z (2 * j + 1)) else 0) := by
  have h1 : b ^ 2 * ((range 64).sum fun j => z (2 * j + 1)) ≤
      (range 64).sum fun j => I.sum fun i =>
        if i + ((2 * j + 1 : ℕ) : ZMod (2 ^ a)) ∉ I then b * (b * z (2 * j + 1)) else 0 := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    obtain ⟨i, hi, hiI⟩ := odd_shift_leaves_proper_union a (2 * j + 1) (odd_two_mul_add_one j) I hne hprop
    have := single_le_sum (f := fun i => if i + ((2 * j + 1 : ℕ) : ZMod (2 ^ a)) ∉ I then
      b * (b * z (2 * j + 1)) else 0) (fun _ _ => Nat.zero_le _) hi
    simp only [hiI, not_false_eq_true, if_true] at this
    calc b ^ 2 * z (2 * j + 1) = b * (b * z (2 * j + 1)) := by ring
      _ ≤ _ := this
  refine ⟨h1, ?_⟩
  intro d A hk hd hb hz hA
  have hW : ((range 64).sum fun j => z (2 * j + 1)) = (range 64).sum fun j => d + (2 * j + 1) :=
    sum_congr rfl fun j _ => hz _
  obtain ⟨-, hlt, -⟩ := construction_numbers (2 ^ a) d b ((range 64).sum fun j => d + (2 * j + 1)) A
    hk hd hb rfl hA
  rw [hW] at h1
  omega

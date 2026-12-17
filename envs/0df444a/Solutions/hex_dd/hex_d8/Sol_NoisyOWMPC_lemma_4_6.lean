-- Prove2me | solution 1 for NoisyOWMPC.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:29:16.371483+00:00
-- url     : https://prove2.me/submissions/f685d010-967e-4ba4-9c94-2d8fe1aa410d

import Mathlib
import Definitions.hex_02.hex_80.Def_NoisyOWMPC_NoisePreserving

/-
Prove2Me target NoisyOWMPC.lemma_4_6
ddd8a036-b1d5-433e-8709-512d5329f53c

Suppose a stochastic map K degrades the complementary channel to C_i.
Lift K to the full output by ignoring coordinate i. At every fixed input,
the product law makes the resampled output independent of the original
coordinate i, and degradation ensures that both outputs have law C_i.
For the witness input u, write p for the probability that the preserved
bit is true. The two bits are independent Bernoulli(p), so their agreement
probability is p² + (1 − p)². Invariance makes this equal to one, contradicting
0 < p < 1. The same factorization covers the empty complement when k = 1.
-/
open NoisyOWMPC
theorem solution {k : ℕ} {X : Type} {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (hβ : NoisePreserving C β) (i : Fin k) :
    ¬ Degraded (C i).P (minusP C i) := by
  classical
  rintro ⟨K, hK, hd⟩
  let L : (∀ j, Y j) → Y i → ℝ := fun y => K (fun j => y j)
  have hs : IsStoch L := ⟨fun _ => hK.1 _, fun _ => hK.2 _⟩
  -- A resampling from the complement is independent of the original output.
  have factor (x : X) (z : Y i) (f : Y i → ℝ) :
      ∑ y, jointP C x y * L y z * f (y i) =
        (∑ a, (C i).P x a * f a) * (C i).P x z := by
    let g := fun t : Y i × (∀ j : {j : Fin k // j ≠ i}, Y j) =>
      ((C i).P x t.1 * f t.1) * (minusP C i x t.2 * K t.2 z)
    calc
      _ = ∑ y, g (Equiv.piSplitAt i Y y) := by
        apply Finset.sum_congr rfl
        intro y _
        unfold jointP
        rw [Fintype.prod_eq_mul_prod_compl i]
        rw [Finset.prod_subtype (p := fun j => j ≠ i) ({i}ᶜ : Finset (Fin k)) (by simp)]
        change ((C i).P x (y i) * minusP C i x (fun j => y j)) * L y z * f (y i) =
          ((C i).P x (y i) * f (y i)) * (minusP C i x (fun j => y j) * L y z)
        ring
      _ = ∑ t, g t := (Equiv.piSplitAt i Y).sum_comp g
      _ = _ := by
        rw [Fintype.sum_prod_type, hd x z, Finset.sum_mul]
        simp only [g, Finset.mul_sum]
  have hm (x : X) (z : Y i) : ∑ y, jointP C x y * L y z = (C i).P x z := by
    simpa only [mul_one, (C i).sum_one, one_mul] using factor x z (fun _ => 1)
  obtain ⟨⟨u, hp, hq⟩, hinv, _⟩ := hβ i
  have agree := hinv L hs hm u
  rw [Finset.sum_comm] at agree
  let b : Y i → ℝ := fun a => if β i u a then 1 else 0
  let p := ∑ a, (C i).P u a * b a
  change 0 < p at hp
  change p < 1 at hq
  have hfalse : (∑ a, (C i).P u a * (1 - b a)) = 1 - p := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, (C i).sum_one, p]
  have prob (z : Y i) :
      (∑ a, (C i).P u a * (if β i u z = β i u a then 1 else 0)) =
        p * b z + (1 - p) * (1 - b z) := by
    cases hz : β i u z
    · have h : ∀ a, (if false = β i u a then (1 : ℝ) else 0) = 1 - b a := by
        intro a
        simp only [b]
        cases β i u a <;> simp
      simp only [h, hfalse]
      simp [b, hz]
    · simp [b, hz, p]
  have eq : p * p + (1 - p) * (1 - p) = 1 := by
    calc
      _ = p * (∑ z, (C i).P u z * b z) +
          (1 - p) * (∑ z, (C i).P u z * (1 - b z)) := by rw [hfalse]
      _ = ∑ z, ∑ y, jointP C u y * L y z * (if β i u z = β i u (y i) then 1 else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        rw [factor u z (fun a => if β i u z = β i u a then 1 else 0), prob]
        ring
      _ = 1 := agree
  nlinarith [mul_pos hp (sub_pos.mpr hq)]
#print axioms solution

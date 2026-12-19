-- Prove2me | solution 1 for ProperEqExtensive.Christmas.qpe_not_proper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:22:44.905006+00:00
-- url     : https://prove2.me/submissions/6ab80f08-502a-46e0-b94e-bfaff9fcc2e9

import Mathlib
import Definitions.hex_62.hex_be.Def_ProperEqExtensive_Christmas
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE
import Theorems.hex_29.hex_6c.Thm_ProperEqExtensive_Christmas_unique_proper

open Filter Topology

namespace ProperEqExtensive.Christmas
open ProperEqExtensive

lemma erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
lemma erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

lemma uvec0 (x : game.Profile) : game.uvec 0 x =
    ![0, 0, 0, -(2 * x 1 1 + x 1 2), -(x 1 3), -(x 1 1 + 2 * x 1 2), -(x 1 4)] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase0, List.filter, leaf, sq] <;> ring

lemma uvec1 (x : game.Profile) : game.uvec 1 x =
    ![0, 2 * x 0 3 + x 0 5, x 0 3 + 2 * x 0 5, x 0 4, x 0 6] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase1, List.filter, leaf, sq] <;> ring

lemma acts1_0 : p1.acts 0 = {1, 2} := by decide
lemma acts1_1 : p1.acts 1 = {3, 4} := by decide
lemma acts1_2 : p1.acts 2 = {5, 6} := by decide
lemma acts2_0 : p2.acts 0 = {1, 2} := by decide
lemma acts2_1 : p2.acts 1 = {3, 4} := by decide

lemma seq1 (x : Fin 7 → ℝ) : x ∈ p1.seqPoly ↔
    x 0 = 1 ∧ x 0 = x 1 + x 2 ∧ x 1 = x 3 + x 4 ∧ x 2 = x 5 + x 6 ∧ ∀ σ, 0 ≤ x σ := by
  constructor
  · rintro ⟨h0, hj, hnn⟩
    have e0 := hj 0
    have e1 := hj 1
    have e2 := hj 2
    rw [acts1_0] at e0
    rw [acts1_1] at e1
    rw [acts1_2] at e2
    simp [Finset.sum_pair] at e0 e1 e2
    exact ⟨h0, e0, e1, e2, hnn⟩
  · rintro ⟨h0, e0, e1, e2, hnn⟩
    refine ⟨h0, fun j => ?_, hnn⟩
    match j with
    | 0 => rw [acts1_0]; simpa [Finset.sum_pair] using e0
    | 1 => rw [acts1_1]; simpa [Finset.sum_pair] using e1
    | 2 => rw [acts1_2]; simpa [Finset.sum_pair] using e2

lemma seq2 (y : Fin 5 → ℝ) : y ∈ p2.seqPoly ↔
    y 0 = 1 ∧ y 0 = y 1 + y 2 ∧ y 0 = y 3 + y 4 ∧ ∀ σ, 0 ≤ y σ := by
  constructor
  · rintro ⟨h0, hj, hnn⟩
    have e0 := hj 0
    have e1 := hj 1
    rw [acts2_0] at e0
    rw [acts2_1] at e1
    simp [Finset.sum_pair] at e0 e1
    exact ⟨h0, e0, e1, hnn⟩
  · rintro ⟨h0, e0, e1, hnn⟩
    refine ⟨h0, fun j => ?_, hnn⟩
    match j with
    | 0 => rw [acts2_0]; simpa [Finset.sum_pair] using e0
    | 1 => rw [acts2_1]; simpa [Finset.sum_pair] using e1

lemma ip7 (u x : Fin 7 → ℝ) : ip u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 +
    u 5 * x 5 + u 6 * x 6 := by
  simp [ip, Fin.sum_univ_succ]; ring

lemma ip5 (u x : Fin 5 → ℝ) : ip u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 := by
  simp [ip, Fin.sum_univ_succ]; ring


lemma ustar_eq_of (T : TFDP) (u : Fin T.m → ℝ) (σ : Fin T.m) (v : ℝ) (pt : Fin T.m → ℝ)
    (hpt : pt ∈ T.seqPoly) (hσ : pt σ = 1) (hv : ip u pt = v)
    (hub : ∀ x ∈ T.seqPoly, x σ = 1 → ip u x ≤ v) : T.ustar u σ = v := by
  unfold TFDP.ustar
  apply IsGreatest.csSup_eq
  refine ⟨⟨pt, ⟨hpt, hσ⟩, hv⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, hxσ⟩, rfl⟩
  exact hub x hx hxσ

/-! Pure strategies of player 1. -/
abbrev pHG : Fin 7 → ℝ := ![1, 1, 0, 1, 0, 0, 0]
abbrev pHN : Fin 7 → ℝ := ![1, 1, 0, 0, 1, 0, 0]
abbrev pTG : Fin 7 → ℝ := ![1, 0, 1, 0, 0, 1, 0]
abbrev pTN : Fin 7 → ℝ := ![1, 0, 1, 0, 0, 0, 1]

lemma mem_of_vals (x : Fin 7 → ℝ) (h0 : x 0 = 1) (e0 : x 0 = x 1 + x 2) (e1 : x 1 = x 3 + x 4)
    (e2 : x 2 = x 5 + x 6) (hnn : ∀ σ, 0 ≤ x σ) : x ∈ p1.seqPoly :=
  (seq1 x).2 ⟨h0, e0, e1, e2, hnn⟩

lemma pHG_mem : pHG ∈ p1.seqPoly := mem_of_vals _ (by simp) (by simp) (by simp) (by simp)
  (fun σ => by fin_cases σ <;> simp)
lemma pHN_mem : pHN ∈ p1.seqPoly := mem_of_vals _ (by simp) (by simp) (by simp) (by simp)
  (fun σ => by fin_cases σ <;> simp)
lemma pTG_mem : pTG ∈ p1.seqPoly := mem_of_vals _ (by simp) (by simp) (by simp) (by simp)
  (fun σ => by fin_cases σ <;> simp)
lemma pTN_mem : pTN ∈ p1.seqPoly := mem_of_vals _ (by simp) (by simp) (by simp) (by simp)
  (fun σ => by fin_cases σ <;> simp)

section U1
variable (A B C D : ℝ)

abbrev U1 : Fin 7 → ℝ := ![0, 0, 0, A, B, C, D]

lemma ipU1 (x : Fin 7 → ℝ) : ip (U1 A B C D) x = A * x 3 + B * x 4 + C * x 5 + D * x 6 := by
  rw [ip7]; simp

lemma us1_3 : p1.ustar (U1 A B C D) 3 = A := by
  refine ustar_eq_of p1 _ 3 A pHG pHG_mem (by simp) (by rw [ipU1]; simp) ?_
  intro x hx h3
  obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
  have h4 : x 4 = 0 := by linarith [hnn 4, hnn 2]
  have h2 : x 2 = 0 := by linarith [hnn 4, hnn 2]
  have h5 : x 5 = 0 := by linarith [hnn 5, hnn 6]
  have h6 : x 6 = 0 := by linarith [hnn 5, hnn 6]
  rw [ipU1, h3, h4, h5, h6]; ring_nf; rfl

lemma us1_4 : p1.ustar (U1 A B C D) 4 = B := by
  refine ustar_eq_of p1 _ 4 B pHN pHN_mem (by simp) (by rw [ipU1]; simp) ?_
  intro x hx h4
  obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
  have h3 : x 3 = 0 := by linarith [hnn 3, hnn 2]
  have h5 : x 5 = 0 := by linarith [hnn 5, hnn 6, hnn 3, hnn 2]
  have h6 : x 6 = 0 := by linarith [hnn 5, hnn 6, hnn 3, hnn 2]
  rw [ipU1, h3, h4, h5, h6]; ring_nf; rfl

lemma us1_5 : p1.ustar (U1 A B C D) 5 = C := by
  refine ustar_eq_of p1 _ 5 C pTG pTG_mem (by simp) (by rw [ipU1]; simp) ?_
  intro x hx h5
  obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
  have h6 : x 6 = 0 := by linarith [hnn 6, hnn 1]
  have h3 : x 3 = 0 := by linarith [hnn 3, hnn 4, hnn 6, hnn 1]
  have h4 : x 4 = 0 := by linarith [hnn 3, hnn 4, hnn 6, hnn 1]
  rw [ipU1, h3, h4, h5, h6]; ring_nf; rfl

lemma us1_6 : p1.ustar (U1 A B C D) 6 = D := by
  refine ustar_eq_of p1 _ 6 D pTN pTN_mem (by simp) (by rw [ipU1]; simp) ?_
  intro x hx h6
  obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
  have h5 : x 5 = 0 := by linarith [hnn 5, hnn 1]
  have h3 : x 3 = 0 := by linarith [hnn 3, hnn 4, hnn 5, hnn 1]
  have h4 : x 4 = 0 := by linarith [hnn 3, hnn 4, hnn 5, hnn 1]
  rw [ipU1, h3, h4, h5, h6]; ring_nf; rfl

lemma us1_1 : p1.ustar (U1 A B C D) 1 = max A B := by
  have hub : ∀ x ∈ p1.seqPoly, x 1 = 1 → ip (U1 A B C D) x ≤ max A B := by
    intro x hx h1
    obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
    have h5 : x 5 = 0 := by linarith [hnn 5, hnn 6]
    have h6 : x 6 = 0 := by linarith [hnn 5, hnn 6]
    rw [ipU1, h5, h6]
    have := mul_le_mul_of_nonneg_right (le_max_left A B) (hnn 3)
    have := mul_le_mul_of_nonneg_right (le_max_right A B) (hnn 4)
    have hs : max A B * x 3 + max A B * x 4 = max A B := by rw [← mul_add, ← e1, h1, mul_one]
    linarith
  rcases le_total A B with h | h
  · exact ustar_eq_of p1 _ 1 _ pHN pHN_mem (by simp) (by rw [ipU1, max_eq_right h]; simp) hub
  · exact ustar_eq_of p1 _ 1 _ pHG pHG_mem (by simp) (by rw [ipU1, max_eq_left h]; simp) hub

lemma us1_2 : p1.ustar (U1 A B C D) 2 = max C D := by
  have hub : ∀ x ∈ p1.seqPoly, x 2 = 1 → ip (U1 A B C D) x ≤ max C D := by
    intro x hx h2
    obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
    have h3 : x 3 = 0 := by linarith [hnn 3, hnn 4]
    have h4 : x 4 = 0 := by linarith [hnn 3, hnn 4]
    rw [ipU1, h3, h4]
    have := mul_le_mul_of_nonneg_right (le_max_left C D) (hnn 5)
    have := mul_le_mul_of_nonneg_right (le_max_right C D) (hnn 6)
    have hs : max C D * x 5 + max C D * x 6 = max C D := by rw [← mul_add, ← e2, h2, mul_one]
    linarith
  rcases le_total C D with h | h
  · exact ustar_eq_of p1 _ 2 _ pTN pTN_mem (by simp) (by rw [ipU1, max_eq_right h]; simp) hub
  · exact ustar_eq_of p1 _ 2 _ pTG pTG_mem (by simp) (by rw [ipU1, max_eq_left h]; simp) hub

lemma us1_0 : p1.ustar (U1 A B C D) 0 = max (max A B) (max C D) := by
  have hub : ∀ x ∈ p1.seqPoly, x 0 = 1 → ip (U1 A B C D) x ≤ max (max A B) (max C D) := by
    intro x hx _
    obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
    rw [ipU1]
    set M := max (max A B) (max C D)
    have hA : A ≤ M := le_trans (le_max_left A B) (le_max_left _ _)
    have hB : B ≤ M := le_trans (le_max_right A B) (le_max_left _ _)
    have hC : C ≤ M := le_trans (le_max_left C D) (le_max_right _ _)
    have hD : D ≤ M := le_trans (le_max_right C D) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right hA (hnn 3)
    have := mul_le_mul_of_nonneg_right hB (hnn 4)
    have := mul_le_mul_of_nonneg_right hC (hnn 5)
    have := mul_le_mul_of_nonneg_right hD (hnn 6)
    have hs : M * x 3 + M * x 4 + (M * x 5 + M * x 6) = M := by
      rw [← mul_add, ← mul_add, ← e1, ← e2, ← mul_add, ← e0, h0, mul_one]
    linarith
  rcases le_total (max A B) (max C D) with h | h
  · rw [max_eq_right h]
    rcases le_total C D with h' | h'
    · exact ustar_eq_of p1 _ 0 _ pTN pTN_mem (by simp)
        (by rw [ipU1, max_eq_right h']; simp) (by rw [← max_eq_right h]; exact hub)
    · exact ustar_eq_of p1 _ 0 _ pTG pTG_mem (by simp)
        (by rw [ipU1, max_eq_left h']; simp) (by rw [← max_eq_right h]; exact hub)
  · rw [max_eq_left h]
    rcases le_total A B with h' | h'
    · exact ustar_eq_of p1 _ 0 _ pHN pHN_mem (by simp)
        (by rw [ipU1, max_eq_right h']; simp) (by rw [← max_eq_left h]; exact hub)
    · exact ustar_eq_of p1 _ 0 _ pHG pHG_mem (by simp)
        (by rw [ipU1, max_eq_left h']; simp) (by rw [← max_eq_left h]; exact hub)

end U1


lemma mem2_of_vals (y : Fin 5 → ℝ) (h0 : y 0 = 1) (e0 : y 0 = y 1 + y 2) (e1 : y 0 = y 3 + y 4)
    (hnn : ∀ σ, 0 ≤ y σ) : y ∈ p2.seqPoly :=
  (seq2 y).2 ⟨h0, e0, e1, hnn⟩

/-- Pure strategies of player 2: `q a b` plays `a` after Gift and `b` after NoGift
(`true` = Heads). -/
abbrev q (a b : Bool) : Fin 5 → ℝ :=
  ![1, if a then 1 else 0, if a then 0 else 1, if b then 1 else 0, if b then 0 else 1]

lemma q_mem (a b : Bool) : q a b ∈ p2.seqPoly := by
  cases a <;> cases b <;>
    exact mem2_of_vals _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

section U2
variable (P Q R S : ℝ)

abbrev U2 : Fin 5 → ℝ := ![0, P, Q, R, S]

lemma ipU2 (y : Fin 5 → ℝ) : ip (U2 P Q R S) y = P * y 1 + Q * y 2 + R * y 3 + S * y 4 := by
  rw [ip5]; simp

lemma half_le (P Q a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P * a + Q * b ≤ max P Q := by
  have := mul_le_mul_of_nonneg_right (le_max_left P Q) ha
  have := mul_le_mul_of_nonneg_right (le_max_right P Q) hb
  have hs : max P Q * a + max P Q * b = max P Q := by rw [← mul_add, hab, mul_one]
  linarith

lemma ipU2_le (y : Fin 5 → ℝ) (hy : y ∈ p2.seqPoly) :
    P * y 1 + Q * y 2 ≤ max P Q ∧ R * y 3 + S * y 4 ≤ max R S := by
  obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
  exact ⟨half_le P Q _ _ (hnn 1) (hnn 2) (by linarith), half_le R S _ _ (hnn 3) (hnn 4) (by linarith)⟩

lemma valq (a b : Bool) : ip (U2 P Q R S) (q a b) =
    (if a then P else Q) + (if b then R else S) := by
  rw [ipU2]; cases a <;> cases b <;> simp

lemma us2_1 : p2.ustar (U2 P Q R S) 1 = P + max R S := by
  have hub : ∀ y ∈ p2.seqPoly, y 1 = 1 → ip (U2 P Q R S) y ≤ P + max R S := by
    intro y hy h1
    obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
    have h2 : y 2 = 0 := by linarith
    have := (ipU2_le P Q R S y hy).2
    rw [ipU2, h1, h2]; linarith
  rcases le_total R S with h | h
  · exact ustar_eq_of p2 _ 1 _ (q true false) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_right h]; simp) hub
  · exact ustar_eq_of p2 _ 1 _ (q true true) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_left h]; simp) hub

lemma us2_2 : p2.ustar (U2 P Q R S) 2 = Q + max R S := by
  have hub : ∀ y ∈ p2.seqPoly, y 2 = 1 → ip (U2 P Q R S) y ≤ Q + max R S := by
    intro y hy h2
    obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
    have h1 : y 1 = 0 := by linarith
    have := (ipU2_le P Q R S y hy).2
    rw [ipU2, h1, h2]; linarith
  rcases le_total R S with h | h
  · exact ustar_eq_of p2 _ 2 _ (q false false) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_right h]; simp) hub
  · exact ustar_eq_of p2 _ 2 _ (q false true) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_left h]; simp) hub

lemma us2_3 : p2.ustar (U2 P Q R S) 3 = R + max P Q := by
  have hub : ∀ y ∈ p2.seqPoly, y 3 = 1 → ip (U2 P Q R S) y ≤ R + max P Q := by
    intro y hy h3
    obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
    have h4 : y 4 = 0 := by linarith
    have := (ipU2_le P Q R S y hy).1
    rw [ipU2, h3, h4]; linarith
  rcases le_total P Q with h | h
  · exact ustar_eq_of p2 _ 3 _ (q false true) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_right h]; simp; ring) hub
  · exact ustar_eq_of p2 _ 3 _ (q true true) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_left h]; simp; ring) hub

lemma us2_4 : p2.ustar (U2 P Q R S) 4 = S + max P Q := by
  have hub : ∀ y ∈ p2.seqPoly, y 4 = 1 → ip (U2 P Q R S) y ≤ S + max P Q := by
    intro y hy h4
    obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
    have h3 : y 3 = 0 := by linarith
    have := (ipU2_le P Q R S y hy).1
    rw [ipU2, h3, h4]; linarith
  rcases le_total P Q with h | h
  · exact ustar_eq_of p2 _ 4 _ (q false false) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_right h]; simp; ring) hub
  · exact ustar_eq_of p2 _ 4 _ (q true false) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_left h]; simp; ring) hub

lemma us2_0 : p2.ustar (U2 P Q R S) 0 = max P Q + max R S := by
  have hub : ∀ y ∈ p2.seqPoly, y 0 = 1 → ip (U2 P Q R S) y ≤ max P Q + max R S := by
    intro y hy _
    have := ipU2_le P Q R S y hy
    rw [ipU2]; linarith [this.1, this.2]
  have key : ∀ a b : Bool, (if a then P else Q) = max P Q → (if b then R else S) = max R S →
      p2.ustar (U2 P Q R S) 0 = max P Q + max R S := fun a b ha hb =>
    ustar_eq_of p2 _ 0 _ (q a b) (q_mem _ _) (by simp) (by rw [valq, ha, hb]) hub
  rcases le_total P Q with h | h <;> rcases le_total R S with h' | h'
  · exact key false false (by simp [max_eq_right h]) (by simp [max_eq_right h'])
  · exact key false true (by simp [max_eq_right h]) (by simp [max_eq_left h'])
  · exact key true false (by simp [max_eq_left h]) (by simp [max_eq_right h'])
  · exact key true true (by simp [max_eq_left h]) (by simp [max_eq_left h'])

end U2


/-- The trembling profiles converging to the non-sensible quasi-perfect equilibrium:
with `e = ε/4` and `p = (1-e)/(2-3e)`, player 1 plays Heads with probability `p`, gives the gift
with probability `2e` after Heads and `e` after Tails; player 2 plays Tails with probability `ε`
after observing Gift and mixes `1/2`–`1/2` after NoGift. -/
noncomputable abbrev qprof (ε : ℝ) : game.Profile
  | 0 => ![1, (1 - ε / 4) / (2 - 3 * (ε / 4)), 1 - (1 - ε / 4) / (2 - 3 * (ε / 4)),
      2 * (ε / 4) * ((1 - ε / 4) / (2 - 3 * (ε / 4))),
      (1 - 2 * (ε / 4)) * ((1 - ε / 4) / (2 - 3 * (ε / 4))),
      (ε / 4) * (1 - (1 - ε / 4) / (2 - 3 * (ε / 4))),
      (1 - ε / 4) * (1 - (1 - ε / 4) / (2 - 3 * (ε / 4)))]
  | 1 => ![1, 1 - ε, ε, 1 / 2, 1 / 2]

lemma qprof_eq (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) : game.IsEpsQuasiPerfectEq ε (qprof ε) := by
  set e := ε / 4 with he
  set p := (1 - e) / (2 - 3 * e) with hp
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 16 := by rw [he]; linarith
  have hden : 0 < 2 - 3 * e := by linarith
  have hp1 : 1 / 2 < p := by rw [hp, lt_div_iff₀ hden]; linarith
  have hp2 : p < 1 := by rw [hp, div_lt_one hden]; linarith
  have hbal : (1 - 2 * e) * p = (1 - e) * (1 - p) := by
    have hpd : p * (2 - 3 * e) = 1 - e := by rw [hp]; exact div_mul_cancel₀ _ hden.ne'
    linear_combination hpd
  have hq0 : qprof ε 0 = ![1, p, 1 - p, 2 * e * p, (1 - 2 * e) * p, e * (1 - p), (1 - e) * (1 - p)] :=
    rfl
  have hq1 : qprof ε 1 = ![1, 1 - ε, ε, 1 / 2, 1 / 2] := rfl
  intro i
  match i with
  | 0 =>
    show p1.IsQuasiPerfectBR (game.uvec 0 (qprof ε)) ε (qprof ε 0)
    have hu : game.uvec 0 (qprof ε) = U1 (-2 + ε) (-(1 / 2)) (-1 - ε) (-(1 / 2)) := by
      rw [uvec0, hq1]; funext σ; fin_cases σ <;> simp <;> ring
    rw [hu, hq0]
    have v3 := us1_3 (-2 + ε) (-(1 / 2)) (-1 - ε) (-(1 / 2))
    have v4 := us1_4 (-2 + ε) (-(1 / 2)) (-1 - ε) (-(1 / 2))
    have v5 := us1_5 (-2 + ε) (-(1 / 2)) (-1 - ε) (-(1 / 2))
    have v6 := us1_6 (-2 + ε) (-(1 / 2)) (-1 - ε) (-(1 / 2))
    have v1 := us1_1 (-2 + ε) (-(1 / 2)) (-1 - ε) (-(1 / 2))
    have v2 := us1_2 (-2 + ε) (-(1 / 2)) (-1 - ε) (-(1 / 2))
    have m1 : max (-2 + ε) (-(1 / 2) : ℝ) = -(1 / 2) := max_eq_right (by linarith)
    have m2 : max (-1 - ε) (-(1 / 2) : ℝ) = -(1 / 2) := max_eq_right (by linarith)
    rw [m1] at v1; rw [m2] at v2
    refine ⟨mem_of_vals _ (by simp) (by simp) (by simp; ring)
      (by simp; ring) (fun σ => ?_), fun σ => ?_, ?_⟩
    · fin_cases σ <;> simp
      all_goals (first | positivity | linarith | (apply mul_nonneg <;> linarith) | (apply mul_pos <;> linarith))
    · fin_cases σ <;> simp
      all_goals (first | positivity | linarith | (apply mul_nonneg <;> linarith) | (apply mul_pos <;> linarith))
    · intro j a ha a' ha' hlt
      match j with
      | 0 =>
        rw [acts1_0] at ha ha'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
        rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;>
          (simp only [v1, v2] at hlt; exact absurd hlt (lt_irrefl _))
      | 1 =>
        rw [acts1_1] at ha ha'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
        rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · show 2 * e * p ≤ ε * p
          nlinarith
        · rw [v3, v4] at hlt; linarith
        · exact absurd hlt (lt_irrefl _)
      | 2 =>
        rw [acts1_2] at ha ha'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
        rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · show e * (1 - p) ≤ ε * (1 - p)
          nlinarith
        · rw [v5, v6] at hlt; linarith
        · exact absurd hlt (lt_irrefl _)
  | 1 =>
    show p2.IsQuasiPerfectBR (game.uvec 1 (qprof ε)) ε (qprof ε 1)
    set P := 2 * (2 * e * p) + e * (1 - p) with hP
    set Q := 2 * e * p + 2 * (e * (1 - p)) with hQ
    set R := (1 - 2 * e) * p with hR
    have hu : game.uvec 1 (qprof ε) = U2 P Q R R := by
      rw [uvec1, hq0]; funext σ; fin_cases σ <;> simp [hbal] <;> rfl
    rw [hu, hq1]
    have hPQ : Q < P := by rw [hP, hQ]; nlinarith
    have v1 := us2_1 P Q R R
    have v2 := us2_2 P Q R R
    have v3 := us2_3 P Q R R
    have v4 := us2_4 P Q R R
    refine ⟨mem2_of_vals _ (by simp) (by simp) (by simp; norm_num)
      (fun σ => ?_), fun σ => ?_, ?_⟩
    · fin_cases σ <;> simp
      all_goals linarith
    · fin_cases σ <;> simp
      all_goals linarith
    · intro j a ha a' ha' hlt
      match j with
      | 0 =>
        rw [acts2_0] at ha ha'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
        rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · rw [v1, v2] at hlt; linarith
        · show ε ≤ ε * 1
          linarith
        · exact absurd hlt (lt_irrefl _)
      | 1 =>
        rw [acts2_1] at ha ha'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
        rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · rw [v3, v4] at hlt; exact absurd hlt (lt_irrefl _)
        · rw [v3, v4] at hlt; exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (lt_irrefl _)

theorem qpe_not_proper' (x : game.Profile) (h0 : x 0 = ![1, 1 / 2, 1 / 2, 0, 1 / 2, 0, 1 / 2])
    (h1 : x 1 = ![1, 1, 0, 1 / 2, 1 / 2]) :
    game.IsQuasiPerfectEq x ∧ ¬ game.IsNFProperEqPoint x := by
  constructor
  · set e : ℕ → ℝ := fun t => 1 / 4 * (1 / ((t : ℝ) + 1)) with he
    have he0 : ∀ t, 0 < e t := fun t => by positivity
    have he1 : ∀ t, e t ≤ 1 / 4 := fun t => by
      rw [he]; dsimp only
      have : 1 / ((t : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
      linarith
    have het : Tendsto e atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)
      rw [mul_zero] at this; exact this
    have hq : Tendsto (fun t => e t / 4) atTop (𝓝 0) := by
      have := het.div_const 4; rw [zero_div] at this; exact this
    have hnum : Tendsto (fun t => 1 - e t / 4) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hq
    have hden : Tendsto (fun t => 2 - 3 * (e t / 4)) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (hq.const_mul 3)
    have hpT : Tendsto (fun t => (1 - e t / 4) / (2 - 3 * (e t / 4))) atTop (𝓝 (1 / 2)) :=
      hnum.div hden (by norm_num)
    have h1p : Tendsto (fun t => 1 - (1 - e t / 4) / (2 - 3 * (e t / 4))) atTop (𝓝 (1 / 2)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hpT
      norm_num at this ⊢; exact this
    refine ⟨fun t => qprof (e t), e, he0, het, ?_, fun t => qprof_eq (e t) (he0 t) (he1 t)⟩
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun σ => ?_
    match i with
    | 0 =>
      rw [h0]
      fin_cases σ
      · exact tendsto_const_nhds
      · exact hpT
      · exact h1p
      · have := (hq.const_mul 2).mul hpT; simp only [mul_zero, zero_mul] at this; exact this
      · have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hq.const_mul 2)).mul hpT
        simp only [mul_zero, sub_zero, one_mul] at this; exact this
      · have := hq.mul h1p; simp only [zero_mul] at this; exact this
      · have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).mul h1p
        simp only [sub_zero, one_mul] at this; exact this
    | 1 =>
      rw [h1]
      fin_cases σ
      · exact tendsto_const_nhds
      · have := (tendsto_const_nhds (x := (1 : ℝ))).sub het; simp only [sub_zero] at this; exact this
      · exact het
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
  · intro hprop
    have := (unique_proper x).1 hprop
    have h11 := congrFun (congrFun this 1) 1
    rw [h1] at h11
    simp [xstar] at h11

end ProperEqExtensive.Christmas

open ProperEqExtensive.Christmas in
theorem solution (x : game.Profile) (h0 : x 0 = ![1, 1 / 2, 1 / 2, 0, 1 / 2, 0, 1 / 2])
    (h1 : x 1 = ![1, 1, 0, 1 / 2, 1 / 2]) :
    game.IsQuasiPerfectEq x ∧ ¬ game.IsNFProperEqPoint x :=
  ProperEqExtensive.Christmas.qpe_not_proper' x h0 h1

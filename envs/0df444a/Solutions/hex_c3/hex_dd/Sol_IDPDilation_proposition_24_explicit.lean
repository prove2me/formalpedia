-- Prove2me | solution 1 for IDPDilation.proposition_24_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:57:50.541069+00:00
-- url     : https://prove2.me/submissions/dc648f7d-3ff9-4964-bd65-933dccf8e07a

import Theorems.hex_ac.hex_6e.Thm_AKS_lcm_lower
import Theorems.hex_36.hex_a3.Thm_IDPDilation_proposition_24

open FourBlockIP.FPT IDPDilation

lemma p24e_fold_dvd (U : ℕ) : ∀ (l : List ℕ) (acc : ℕ), acc ∣ (Finset.Icc 1 U).lcm id →
    (∀ k ∈ l, k + 1 ≤ U) →
    l.foldl (fun acc k => Nat.lcm acc (k + 1)) acc ∣ (Finset.Icc 1 U).lcm id := by
  intro l
  induction l with
  | nil => intro acc h _; simpa using h
  | cons a l ih =>
    intro acc h hl
    simp only [List.foldl_cons]
    apply ih
    · apply Nat.lcm_dvd h
      exact Finset.dvd_lcm (s := Finset.Icc 1 U) (f := id)
        (Finset.mem_Icc.mpr ⟨by omega, hl a (by simp)⟩)
    · intro k hk; exact hl k (by simp [hk])

lemma p24e_lcm_ge (U : ℕ) (hU : 7 ≤ U) : 2 ^ U ≤ (Finset.Icc 1 U).lcm id := by
  have hpos : 0 < (Finset.Icc 1 U).lcm id := by
    rw [Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]; simp
  have h1 : AKS.lcmFirst U ∣ (Finset.Icc 1 U).lcm id := by
    unfold AKS.lcmFirst
    apply p24e_fold_dvd U _ 1 (one_dvd _)
    intro k hk; simp at hk; omega
  exact (AKS.lcm_lower U hU).trans (Nat.le_of_dvd hpos h1)

theorem solution (d Δ : ℕ) (hd : 5 ≤ d) (hΔ : 1 ≤ Δ)
    (hU : 8 ≤ Δ ^ (2 ^ (d - 5))) :
    ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (cost : Fin n → ℤ) (f : SepConvexExt n),
      (∀ i j, |A i j| ≤ (Δ : ℤ)) ∧ DualTDLe A d Finset.univ ∧
      (∀ (j : Fin n) (x : ℝ), f.coord j x = if 0 ≤ x then (((cost j : ℝ) * x : ℝ) : EReal) else ⊤) ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ Lline : AffineSubspace ℝ (Fin m → ℝ), Module.finrank ℝ Lline.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f 0 M) {z | castVec z ∈ Lline}) →
        2 ^ (Δ ^ (2 ^ (d - 5)) - 1) ≤ M := by
  obtain ⟨m, n, A, cost, f, h1, h2, h3, h4⟩ := IDPDilation.proposition_24 d Δ hd hΔ
  exact ⟨m, n, A, cost, f, h1, h2, h3, fun M hM hc =>
    (p24e_lcm_ge _ (by omega)).trans (h4 M hM hc)⟩

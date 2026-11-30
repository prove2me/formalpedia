-- Prove2me | solution 1 for IDPDilation.proposition_23_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:31:20.911283+00:00
-- url     : https://prove2.me/submissions/83f04db6-b842-41e2-938d-0be56eca3762

import Theorems.hex_ac.hex_6e.Thm_AKS_lcm_lower
import Theorems.hex_ab.hex_8f.Thm_IDPDilation_period_lower_bound

open FourBlockIP.FPT

lemma p23e_fold_dvd (U : ℕ) : ∀ (l : List ℕ) (acc : ℕ), acc ∣ (Finset.Icc 1 U).lcm id →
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

lemma p23e_lcm_ge (U : ℕ) (hU : 7 ≤ U) : 2 ^ U ≤ (Finset.Icc 1 U).lcm id := by
  have hpos : 0 < (Finset.Icc 1 U).lcm id := by
    rw [Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]; simp
  have h1 : AKS.lcmFirst U ∣ (Finset.Icc 1 U).lcm id := by
    unfold AKS.lcmFirst
    apply p23e_fold_dvd U _ 1 (one_dvd _)
    intro k hk; simp at hk; omega
  exact (AKS.lcm_lower U hU).trans (Nat.le_of_dvd hpos h1)

theorem solution (Γ : ℕ) (hΓ : 7 ≤ Γ) (f : SepConvexExt Γ)
    (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x then (((((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
    (M : ℕ) (hM : 1 ≤ M)
    (hconv : ∀ Lline : AffineSubspace ℝ (Fin 2 → ℝ), Module.finrank ℝ Lline.direction = 1 →
      ConvexExtensibleOnExt
        (valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) f 0 M)
        {z | castVec z ∈ Lline}) :
    2 ^ Γ ≤ M :=
  (p23e_lcm_ge Γ hΓ).trans (IDPDilation.period_lower_bound Γ f hf M hM hconv)

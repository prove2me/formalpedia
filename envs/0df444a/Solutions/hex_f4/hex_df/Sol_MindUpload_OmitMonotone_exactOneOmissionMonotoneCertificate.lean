-- Prove2me | solution 1 for MindUpload.OmitMonotone.exactOneOmissionMonotoneCertificate
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T09:16:26.99681+00:00
-- url     : https://prove2.me/submissions/e88a80c5-664e-4f3a-b4f4-eb95f0064b07

import Mathlib.Data.Int.Basic


def Fits (e a b c : ℤ) : Prop :=
  ∃ x y z : ℤ, x ≤ y ∧ y ≤ z ∧
    a - e ≤ x ∧ x ≤ a + e ∧ b - e ≤ y ∧ y ≤ b + e ∧ c - e ≤ z ∧ z ≤ c + e

theorem solution (e a b c d : ℤ) (he : 0 ≤ e) :
    (Fits e a b c ∨ Fits e a b d ∨ Fits e a c d ∨ Fits e b c d) ↔
    (let p := 2 * e < a - b
     let q := 2 * e < a - c
     let r := 2 * e < a - d
     let s := 2 * e < b - c
     let t := 2 * e < b - d
     let u := 2 * e < c - d
     ¬ (p ∧ u) ∧ ¬ (q ∧ t) ∧ ¬ (r ∧ s) ∧
       ¬ (p ∧ q ∧ s) ∧ ¬ (p ∧ r ∧ t) ∧ ¬ (q ∧ r ∧ u) ∧ ¬ (s ∧ t ∧ u)) := by
  have hF : ∀ a b c : ℤ, Fits e a b c ↔ (a - b ≤ 2*e ∧ a - c ≤ 2*e ∧ b - c ≤ 2*e) := by
    intro a b c
    constructor
    · rintro ⟨x, y, z, h1, h2, h3, h4, h5, h6, h7, h8⟩
      omega
    · intro h
      exact ⟨a - e, max (a - e) (b - e), max (max (a - e) (b - e)) (c - e), by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
  simp only [hF]
  constructor
  · intro h
    omega
  · intro h
    omega


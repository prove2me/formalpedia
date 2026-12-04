-- Prove2me | solution 1 for JointNonManip.display_6
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T06:49:32.784794+00:00
-- url     : https://prove2.me/submissions/5713a095-98c7-477e-9671-028abb850e0c

import Mathlib
import Definitions.hex_73.hex_ed.Def_JointNonManip_RepeatedPlay

open JointNonManip

variable {A0 : Type} [Fintype A0] [DecidableEq A0]
variable {L : Type} [Fintype L] [DecidableEq L]
variable {Act : L → Type} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]

theorem solution (x : (i : L) → Act i → ℝ) (hx : AGT.IsMixedProfile x)
    (y z : A0 → ℝ) (hy : AGT.IsLottery y) (hz : AGT.IsLottery z)
    (I : Finset ℕ) (c : ℕ → A0) :
    l1dist (∑ t ∈ I, otimes (pointMass (c t)) (AGT.profileProb x))
        ((I.card : ℝ) • otimes y (AGT.profileProb x)) ≤
      l1dist (∑ t ∈ I, (pointMass (c t) - z)) 0 + (I.card : ℝ) * l1dist z y ∧
    ∀ m ε : ℝ, l1dist (∑ t ∈ I, (pointMass (c t) - z)) 0 ≤ m → l1dist z y ≤ ε →
      l1dist (∑ t ∈ I, otimes (pointMass (c t)) (AGT.profileProb x))
        ((I.card : ℝ) • otimes y (AGT.profileProb x)) ≤ m + (I.card : ℝ) * ε := by
  classical
  have hQ0 : ∀ a, 0 ≤ AGT.profileProb x a :=
    fun a => Finset.prod_nonneg (fun j _ => (hx j).1 (a j))
  have hQ1 : ∑ a, AGT.profileProb x a = 1 := by
    unfold AGT.profileProb
    have h := Finset.prod_univ_sum (fun j => (Finset.univ : Finset (Act j)))
      (fun j (b : Act j) => x j b)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    exact Finset.prod_eq_one (fun j _ => (hx j).2)
  have key : l1dist (∑ t ∈ I, otimes (pointMass (c t)) (AGT.profileProb x))
        ((I.card : ℝ) • otimes y (AGT.profileProb x)) =
      ∑ a0, |(∑ t ∈ I, (pointMass (c t) - z)) a0 + (I.card : ℝ) * (z a0 - y a0)| := by
    unfold l1dist
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a0 _
    have e : ∀ a : (i : L) → Act i,
        |(∑ t ∈ I, otimes (pointMass (c t)) (AGT.profileProb x)) (a0, a) -
          ((I.card : ℝ) • otimes y (AGT.profileProb x)) (a0, a)| =
        AGT.profileProb x a *
          |(∑ t ∈ I, (pointMass (c t) - z)) a0 + (I.card : ℝ) * (z a0 - y a0)| := by
      intro a
      have e2 : AGT.profileProb x a *
          |(∑ t ∈ I, (pointMass (c t) - z)) a0 + (I.card : ℝ) * (z a0 - y a0)| =
          |AGT.profileProb x a *
            ((∑ t ∈ I, (pointMass (c t) - z)) a0 + (I.card : ℝ) * (z a0 - y a0))| := by
        rw [abs_mul, abs_of_nonneg (hQ0 a)]
      rw [e2]
      congr 1
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, otimes,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      ring
    rw [Finset.sum_congr rfl (fun a _ => e a), ← Finset.sum_mul, hQ1, one_mul]
  have hmain : l1dist (∑ t ∈ I, otimes (pointMass (c t)) (AGT.profileProb x))
        ((I.card : ℝ) • otimes y (AGT.profileProb x)) ≤
      l1dist (∑ t ∈ I, (pointMass (c t) - z)) 0 + (I.card : ℝ) * l1dist z y := by
    rw [key]
    unfold l1dist
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a0 _
    have h2 : (I.card : ℝ) * |z a0 - y a0| = |(I.card : ℝ) * (z a0 - y a0)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg I.card : (0:ℝ) ≤ (I.card : ℝ))]
    rw [Pi.zero_apply, sub_zero, h2]
    first
      | exact abs_add_le _ _
      | exact abs_add _ _
  exact ⟨hmain, fun m ε hm hε =>
    le_trans hmain (add_le_add hm (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)))⟩

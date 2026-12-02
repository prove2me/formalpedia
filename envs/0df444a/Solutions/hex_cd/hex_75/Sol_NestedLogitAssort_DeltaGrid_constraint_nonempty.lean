-- Prove2me | solution 1 for NestedLogitAssort.DeltaGrid.constraint_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:18.863435+00:00
-- url     : https://prove2.me/submissions/869ece4e-a818-4e79-b1cb-66c7a76c5f21

import Mathlib
import Definitions.hex_68.hex_7a.Def_NestedLogitAssort_DeltaGrid_T
import Definitions.hex_d1.hex_a3.Def_NestedLogitAssort_DeltaGrid_IsApprox15
import Definitions.hex_78.hex_40.Def_NestedLogitAssort_DeltaGrid_InLevelRange
import Definitions.hex_10.hex_13.Def_NestedLogitAssort_DeltaGrid_Feasible15
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

namespace NLDGAux

/-- Ratio bound for real powers of two comparable positive numbers. -/
lemma pow_ratio {a b δ e g : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ δ * b)
    (hba : b ≤ δ * a) (hδ : 1 ≤ δ) (he1 : e ≤ g) (he2 : -e ≤ g) :
    a ^ e ≤ δ ^ g * b ^ e := by
  have hδ0 : 0 < δ := by linarith
  rcases le_or_gt 0 e with he | he
  · calc a ^ e ≤ (δ * b) ^ e := Real.rpow_le_rpow ha.le hab he
      _ = δ ^ e * b ^ e := Real.mul_rpow hδ0.le hb.le
      _ ≤ δ ^ g * b ^ e :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hδ he1)
            (Real.rpow_nonneg hb.le _)
  · have hba' : b / δ ≤ a := by rw [div_le_iff₀ hδ0]; linarith
    calc a ^ e ≤ (b / δ) ^ e := Real.rpow_le_rpow_of_nonpos (div_pos hb hδ0) hba' he.le
      _ = δ ^ (-e) * b ^ e := by
          rw [Real.div_rpow hb.le hδ0.le, Real.rpow_neg hδ0.le, div_eq_inv_mul]
      _ ≤ δ ^ g * b ^ e :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hδ he2)
            (Real.rpow_nonneg hb.le _)

/-- The scalar comparison behind Theorem 12. -/
lemma key {a b A B x δ γ g : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ δ * b)
    (hba : b ≤ δ * a) (hδ : 1 < δ) (hγ0 : 0 ≤ γ) (hγg : γ ≤ g) (hg1 : 1 ≤ g)
    (hA : 0 ≤ A) (hAB : A ≤ δ * B) (hx : 0 ≤ x) :
    a ^ γ * (A / a - δ ^ (2 * g + 1) * x) ≤ δ ^ (g + 1) * (b ^ γ * (B / b - x)) := by
  have hδ0 : 0 < δ := by linarith
  have h1 : a ^ γ * (A / a) = a ^ (γ - 1) * A := by
    rw [Real.rpow_sub_one ha.ne', div_mul_eq_mul_div, mul_div_assoc]
  have h2 : b ^ γ * (B / b) = b ^ (γ - 1) * B := by
    rw [Real.rpow_sub_one hb.ne', div_mul_eq_mul_div, mul_div_assoc]
  have p1 : a ^ (γ - 1) ≤ δ ^ g * b ^ (γ - 1) :=
    pow_ratio ha hb hab hba hδ.le (by linarith) (by linarith)
  have p2 : b ^ γ ≤ δ ^ g * a ^ γ :=
    pow_ratio hb ha hba hab hδ.le hγg (by linarith)
  have e1 : δ ^ (g + 1) = δ ^ g * δ := by
    rw [Real.rpow_add hδ0, Real.rpow_one]
  have e2 : δ ^ (2 * g + 1) = δ ^ (g + 1) * δ ^ g := by
    rw [← Real.rpow_add hδ0]; ring_nf
  have hdg : 0 ≤ δ ^ g := Real.rpow_nonneg hδ0.le _
  have hdg1 : 0 ≤ δ ^ (g + 1) := Real.rpow_nonneg hδ0.le _
  have hbe : 0 ≤ b ^ (γ - 1) := Real.rpow_nonneg hb.le _
  have i1 : a ^ (γ - 1) * A ≤ δ ^ (g + 1) * (b ^ (γ - 1) * B) := by
    calc a ^ (γ - 1) * A ≤ (δ ^ g * b ^ (γ - 1)) * A := mul_le_mul_of_nonneg_right p1 hA
      _ ≤ (δ ^ g * b ^ (γ - 1)) * (δ * B) :=
          mul_le_mul_of_nonneg_left hAB (mul_nonneg hdg hbe)
      _ = δ ^ (g + 1) * (b ^ (γ - 1) * B) := by rw [e1]; ring
  have i2 : δ ^ (g + 1) * (b ^ γ * x) ≤ δ ^ (2 * g + 1) * (a ^ γ * x) := by
    calc δ ^ (g + 1) * (b ^ γ * x) ≤ δ ^ (g + 1) * ((δ ^ g * a ^ γ) * x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p2 hx) hdg1
      _ = δ ^ (2 * g + 1) * (a ^ γ * x) := by rw [e2]; ring
  have hL : a ^ γ * (A / a - δ ^ (2 * g + 1) * x)
      = a ^ (γ - 1) * A - δ ^ (2 * g + 1) * (a ^ γ * x) := by
    rw [← h1]; ring
  have hR : δ ^ (g + 1) * (b ^ γ * (B / b - x))
      = δ ^ (g + 1) * (b ^ (γ - 1) * B) - δ ^ (g + 1) * (b ^ γ * x) := by
    rw [← h2]; ring
  rw [hL, hR]
  linarith

end NLDGAux

open NestedLogitAssort.DeltaGrid

theorem solution {M : Type*} {n : ℕ} (I : Instance M n) (i : M)
    (hw0 : 0 ≤ I.w0 i) (hv : ∀ j, 0 ≤ I.v i j) (hr : ∀ j, 0 ≤ I.r i j)
    (γbar : ℝ) (hγ0 : 0 ≤ I.γ i) (hγle : I.γ i ≤ γbar) (hγbar1 : 1 < γbar)
    (δ : ℝ) (hδ : 1 < δ) (x : ℝ) (hx : 0 ≤ x) (Shat : ℤ → Finset (Fin n))
    (hShat : ∀ l, InLevelRange I δ i l → Feasible15 I δ i l → IsApprox15 I δ i l (Shat l))
    (yi : ℝ) (hy : ∀ l, InLevelRange I δ i l → Feasible15 I δ i l → T I i (Shat l) x ≤ yi)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hpos : 0 < V I i S) :
    T I i S (δ ^ (2 * γbar + 1) * x) ≤ δ ^ (γbar + 1) * yi := by
  obtain ⟨j, hj⟩ := hS
  have hδ0 : 0 < δ := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow hpos hδ
  have hsub : (k + 1 - 1 : ℤ) = k := by ring
  have hlev : InLevelRange I δ i (k + 1) := by
    refine ⟨⟨j, ?_⟩, ?_⟩
    · have : I.v i j ≤ ∑ j ∈ S, I.v i j :=
        Finset.single_le_sum (fun j _ => hv j) hj
      have hV : V I i S = I.w0 i + ∑ j ∈ S, I.v i j := rfl
      linarith
    · rw [hsub]
      have : ∑ j ∈ S, I.v i j ≤ ∑ j, I.v i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun j _ _ => hv j)
      have hV : V I i S = I.w0 i + ∑ j ∈ S, I.v i j := rfl
      linarith
  have hwin : Window I δ i (k + 1) S := by
    refine ⟨?_, hk2⟩
    rw [hsub]; exact hk1.le
  have hfe : Feasible15 I δ i (k + 1) := ⟨S, hwin⟩
  obtain ⟨⟨hb1, hb2⟩, hbest⟩ := hShat (k + 1) hlev hfe
  rw [hsub] at hb1
  have hbound := hy (k + 1) hlev hfe
  have hdk : 0 < δ ^ k := zpow_pos hδ0 k
  have hsucc : δ ^ (k + 1) = δ ^ k * δ := zpow_add_one₀ hδ0.ne' k
  have hbpos : 0 < V I i (Shat (k + 1)) := lt_of_lt_of_le hdk hb1
  have hab : V I i S ≤ δ * V I i (Shat (k + 1)) := by
    rw [hsucc] at hk2
    nlinarith
  have hba : V I i (Shat (k + 1)) ≤ δ * V I i S := by
    rw [hsucc] at hb2
    nlinarith
  have hAnn : 0 ≤ ∑ j ∈ S, I.r i j * I.v i j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hr j) (hv j))
  have hK := NLDGAux.key hpos hbpos hab hba hδ hγ0 hγle hγbar1.le hAnn (hbest S hwin) hx
  have hstep : δ ^ (γbar + 1) * T I i (Shat (k + 1)) x ≤ δ ^ (γbar + 1) * yi :=
    mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hδ0.le _)
  unfold T R at hstep ⊢
  linarith

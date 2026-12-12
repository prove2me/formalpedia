-- Prove2me | solution 1 for ExPostPrivacy.lemma_2_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:34:58.8021+00:00
-- url     : https://prove2.me/submissions/18679b09-bd77-4d84-94ca-45c5134e6b19
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_77.hex_89.Thm_ExPostPrivacy_compProd_renyi
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ExPostPrivacy
open scoped ProbabilityTheory ENNReal

private theorem joint_le {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (U K : Kernel Y Z) [IsMarkovKernel U] [IsMarkovKernel K]
    (δ₁ δ₂ : ℝ) (hd₁ : δ₁ ∈ Set.Icc (0 : ℝ) 1) (hd₂ : δ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp : ENNReal.ofReal (1-δ₁) • P ≤ Q)
    (hu : ∀ y, ENNReal.ofReal (1-δ₂) • U y ≤ K y) :
    ENNReal.ofReal (1-min 1 (δ₁ + δ₂)) • (P ⊗ₘ U) ≤ Q ⊗ₘ K := by
  have hcost : 1-min 1 (δ₁ + δ₂) ≤ (1-δ₁)*(1-δ₂) := by
    rcases le_total 1 (δ₁ + δ₂) with h|h
    · rw [min_eq_left h, sub_self]
      exact mul_nonneg (sub_nonneg.mpr hd₁.2) (sub_nonneg.mpr hd₂.2)
    · rw [min_eq_right h]
      nlinarith [mul_nonneg hd₁.1 hd₂.1]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul, Measure.compProd_apply hS, Measure.compProd_apply hS]
  apply le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcost) _)
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hd₁.2), mul_assoc]
  apply le_trans _ (lintegral_mono' hp (fun y => hu y (Prod.mk y ⁻¹' S)))
  rw [lintegral_smul_measure, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (lintegral_const_mul_le _ _) _


theorem solution {X Y Z : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] (adj : X → X → Prop)
    (M : Mechanism X Y) (K : X → Kernel Y Z) (hK : ∀ x, IsMarkovKernel (K x))
    (ρ₁ ρ₂ δ₁ δ₂ : ℝ) (hr₁ : 0 ≤ ρ₁) (hr₂ : 0 ≤ ρ₂)
    (hd₁ : δ₁ ∈ Set.Icc (0 : ℝ) 1) (hd₂ : δ₂ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : ∀ x x', adj x x' → Approx (M.law x) (M.law x') ρ₁ δ₁)
    (h₂ : ∀ x x', adj x x' → ∃ U V : Kernel Y Z, IsMarkovKernel U ∧ IsMarkovKernel V ∧
      ∀ y, Good (K x y) (K x' y) (U y) (V y) ρ₂ δ₂) :
    let J := fun x => M.law x ⊗ₘ K x
    ∀ x x', adj x x' → Approx (J x) (J x') (ρ₁ + ρ₂) (min 1 (δ₁ + δ₂)) := by

  intro J x x' hx
  obtain ⟨P,Q,hp,hq,_,_,hP,hQ,hz⟩ := h₁ x x' hx
  obtain ⟨U,V,hu,hv,hgood⟩ := h₂ x x' hx
  have hm := M.isProb
  refine ⟨P ⊗ₘ U,Q ⊗ₘ V,inferInstance,inferInstance,
    le_min zero_le_one (add_nonneg hd₁.1 hd₂.1),min_le_left _ _,
    joint_le P (M.law x) U (K x) _ _ hd₁ hd₂ hP (fun y => (hgood y).2.2.1),
    joint_le Q (M.law x') V (K x') _ _ hd₁ hd₂ hQ (fun y => (hgood y).2.2.2.1),?_⟩
  intro a ha
  rw [add_mul]
  exact ⟨compProd_renyi P Q U V a _ _ ha (hz a ha).1 (fun y => ((hgood y).2.2.2.2 a ha).1),
    compProd_renyi Q P V U a _ _ ha (hz a ha).2 (fun y => ((hgood y).2.2.2.2 a ha).2)⟩

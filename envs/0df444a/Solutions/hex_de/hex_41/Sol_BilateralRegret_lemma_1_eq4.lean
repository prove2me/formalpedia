-- Prove2me | solution 1 for BilateralRegret.lemma_1_eq4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:00:28.53877+00:00
-- url     : https://prove2.me/submissions/5e07dcfe-dca5-48ee-819f-201b4a46f064

import Mathlib
import Definitions.hex_34.hex_b9.Def_BilateralRegret_GFT
import Theorems.hex_bf.hex_e5.Thm_BilateralRegret_lemma_1_eq3

open MeasureTheory ProbabilityTheory BilateralRegret

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S B U : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B) (hUm : Measurable U)
    (hS : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Set.Icc (0 : ℝ) 1)
    (hU : P.map U = unif) (hind : iIndepFun ![S, B, U] P)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, GFT p (S ω) (B ω) ∂P =
      P.real {ω | S ω ≤ p} * P.real {ω | p ≤ U ω ∧ U ω ≤ B ω}
        + P.real {ω | p ≤ B ω} * P.real {ω | S ω ≤ U ω ∧ U ω ≤ p} := by
  have hm : ∀ i, Measurable (![S, B, U] i) := fun i => by fin_cases i <;> simpa
  have h01_2 := hind.indepFun_prodMk hm 0 1 2 (by decide) (by decide)
  have h12_0 := hind.indepFun_prodMk hm 1 2 0 (by decide) (by decide)
  have h02_1 := hind.indepFun_prodMk hm 0 2 1 (by decide) (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h01_2 h12_0 h02_1
  rw [lemma_1_eq3 P S B U hSm hBm hUm hS hB hU h01_2.symm p hp]
  have hA : P.real {ω | S ω ≤ p ∧ p ≤ U ω ∧ U ω ≤ B ω}
      = P.real {ω | S ω ≤ p} * P.real {ω | p ≤ U ω ∧ U ω ≤ B ω} := by
    have := h12_0.symm.measure_inter_preimage_eq_mul (Set.Iic p)
      {x : ℝ × ℝ | p ≤ x.2 ∧ x.2 ≤ x.1} measurableSet_Iic
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal this
  have hB' : P.real {ω | S ω ≤ U ω ∧ U ω ≤ p ∧ p ≤ B ω}
      = P.real {ω | p ≤ B ω} * P.real {ω | S ω ≤ U ω ∧ U ω ≤ p} := by
    have := h02_1.symm.measure_inter_preimage_eq_mul (Set.Ici p)
      {x : ℝ × ℝ | x.1 ≤ x.2 ∧ x.2 ≤ p} measurableSet_Ici
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    convert congrArg ENNReal.toReal this using 3
    ext ω
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩
    all_goals rfl
  rw [hA, hB']

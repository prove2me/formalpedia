-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalRestrictedDividendMass
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T23:28:55.726626+00:00
-- url     : https://prove2.me/submissions/daddb4f1-c7a6-422f-a719-1be8e9367eb7

import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The actual accumulated payable mass, frozen at a finite closed stopped
horizon. At positive ruin this excludes the payment right atom. At zero it
includes the admissible initial atom, even if ruin is immediate. -/
noncomputable def classicalRestrictedFrozenPaidAux (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (θ t : ℝ≥0) : ℝ :=
  if t < θ then rightLimit D t ω
  else if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then rightLimit D θ ω
  else D θ ω

theorem solution (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (θ t : ℝ≥0)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    ((dividendMeasure D ω).restrict
        (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))) (Icc 0 (t : ℝ)) =
      ENNReal.ofReal (classicalRestrictedFrozenPaidAux X D x ω θ t) := by
  rw [Measure.restrict_apply measurableSet_Icc]
  by_cases htθ : t < θ
  · -- Case `t < θ`: the restricted set meets `[0, t]` in all of `[0, t]`.
    have hset : Icc (0 : ℝ) (t : ℝ) ∩
        (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ)) = Icc (0 : ℝ) (t : ℝ) := by
      ext s
      simp only [mem_inter_iff, mem_Icc, mem_Iic, paymentTimes, Set.mem_ofPred_eq]
      constructor
      · intro hs
        exact hs.1
      · intro hs
        have hsθ : s < (θ : ℝ) := lt_of_le_of_lt hs.2 (by exact_mod_cast htθ)
        refine ⟨hs, ⟨⟨hs.1, Or.inr ?_⟩, hsθ.le⟩⟩
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_coe_iff hs.1).mpr hsθ) hθ
    rw [hset,
      AvramDividend.Classical.avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD ω t]
    simp only [classicalRestrictedFrozenPaidAux, if_pos htθ]
  · have hθt : θ ≤ t := not_lt.mp htθ
    by_cases hcond : θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω
    · -- Case `θ ≤ t` with the initial atom or a strict pre-ruin cut:
      -- the restricted set meets `[0, t]` in `[0, θ]`.
      have hset : Icc (0 : ℝ) (t : ℝ) ∩
          (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ)) = Icc (0 : ℝ) (θ : ℝ) := by
        ext s
        simp only [mem_inter_iff, mem_Icc, mem_Iic, paymentTimes, Set.mem_ofPred_eq]
        constructor
        · intro hs
          exact ⟨hs.2.1.1, hs.2.2⟩
        · intro hs
          have hst : s ≤ (t : ℝ) := le_trans hs.2 (by exact_mod_cast hθt)
          refine ⟨⟨hs.1, hst⟩, ⟨⟨hs.1, ?_⟩, hs.2⟩⟩
          by_cases hs0 : s = 0
          · exact Or.inl hs0
          · refine Or.inr ?_
            rcases hcond with hθ0 | hθlt
            · exfalso
              apply hs0
              have hθr : (θ : ℝ) = 0 := by rw [hθ0]; simp
              have hsle : s ≤ 0 := by simpa [hθr] using hs.2
              linarith [hs.1, hsle]
            · exact lt_of_le_of_lt (ENNReal.ofReal_le_coe.mpr hs.2) hθlt
      rw [hset,
        AvramDividend.Classical.avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD ω θ]
      simp only [classicalRestrictedFrozenPaidAux, if_neg htθ, if_pos hcond]
    · -- Case `θ ≤ t` at a positive ruin time: the endpoint atom is excluded,
      -- so the restricted set meets `[0, t]` in `[0, θ)`.
      have hθ0 : θ ≠ 0 := fun h => hcond (Or.inl h)
      have hnotlt : ¬ (θ : ℝ≥0∞) < ruinTime X x D ω := fun h => hcond (Or.inr h)
      have hσeq : (θ : ℝ≥0∞) = ruinTime X x D ω :=
        le_antisymm hθ (not_lt.mp hnotlt)
      have hset : Icc (0 : ℝ) (t : ℝ) ∩
          (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ)) = Ico (0 : ℝ) (θ : ℝ) := by
        ext s
        simp only [mem_inter_iff, mem_Icc, mem_Ico, mem_Iic, paymentTimes, Set.mem_ofPred_eq]
        constructor
        · intro hs
          refine ⟨hs.2.1.1, ?_⟩
          refine lt_of_le_of_ne hs.2.2 ?_
          intro hseq
          rcases hs.2.1.2 with hs0 | hslt
          · apply hθ0
            have hθr : (θ : ℝ) = 0 := by rw [← hseq]; exact hs0
            exact_mod_cast hθr
          · rw [hseq, ENNReal.ofReal_coe_nnreal, hσeq] at hslt
            exact lt_irrefl _ hslt
        · intro hs
          have hst : s ≤ (t : ℝ) := le_trans hs.2.le (by exact_mod_cast hθt)
          refine ⟨⟨hs.1, hst⟩, ⟨⟨hs.1, Or.inr ?_⟩, hs.2.le⟩⟩
          have hlt : ENNReal.ofReal s < (θ : ℝ≥0∞) :=
            (ENNReal.ofReal_lt_coe_iff hs.1).mpr hs.2
          rwa [hσeq] at hlt
      rw [hset,
        AvramDividend.Classical.dividendMeasure_Ico_zero_eq_dividendValue D hD ω θ]
      simp only [classicalRestrictedFrozenPaidAux, if_neg htθ, if_neg hcond]

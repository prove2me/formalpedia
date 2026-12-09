-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.marginalLowerBoundGivesNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:18.720876+00:00
-- url     : https://prove2.me/submissions/6c286ab5-974b-4bac-acba-833f3e282c0a

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- A deterministic lower bound common to all Lévy marginals rules out any
negative increment of positive probability, by repeating the increment. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (b : ℝ)
    (hBound : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, -b ≤ L.X t ω) :
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ L.X t ω := by
  letI : IsProbabilityMeasure P := L.isProbability
  intro t
  rw [ae_iff]
  simp only [not_le]
  by_contra! hNz
  obtain ⟨e,he,hNeg⟩ : ∃ e > 0, 0 < P {ω | L.X t ω < -e} := by
    by_contra! hNo
    have H : (⋃ n : ℕ, {ω | L.X t ω < -(1/(n+1 : ℝ))}) = {ω | L.X t ω < 0} := by
      ext ω
      simp only [mem_iUnion,mem_setOf_eq]
      constructor
      · rintro ⟨n,hn⟩
        exact hn.trans_le (neg_nonpos.mpr (by positivity))
      · intro hh
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hh)
        exact ⟨n,by linarith⟩
    apply hNz
    rw [←H,measure_iUnion_null_iff]
    intro n
    exact le_antisymm (hNo _ (by positivity)) bot_le
  let A (n : ℕ) : Set Ω := {ω | L.X ((n : ℝ≥0)*t) ω ≤ -(n : ℝ)*e}
  have hA (n : ℕ) : 0 < P (A n) := by
    induction n with
    | zero =>
      have H : A 0 = univ := by ext ω; simp [A,L.X_zero]
      rw [H,measure_univ]
      exact zero_lt_one
    | succ n ih =>
      let s := (n : ℝ≥0)*t
      let s' := (n+1 : ℝ≥0)*t
      let Y (ω : Ω) := L.X s' ω-L.X s ω
      let E : Set Ω := Y ⁻¹' Iio (-e)
      have hs : s ≤ s' := by dsimp [s,s']; gcongr; exact le_add_right le_rfl
      have hd : s'-s = t := by
        apply NNReal.coe_injective
        rw [NNReal.coe_sub hs]
        push_cast [s,s']
        ring
      have hY := L.stationaryIncrements s s' hs
      rw [hd] at hY
      have hE : 0 < P E := by
        rw [show P E = P {ω | L.X t ω < -e} from hY.measure_mem_eq measurableSet_Iio]
        exact hNeg
      have hMe : MeasurableSet[MeasurableSpace.comap Y inferInstance] E :=
        MeasurableSpace.measurableSet_comap.mpr ⟨Iio (-e),measurableSet_Iio,rfl⟩
      have hMa : MeasurableSet[𝓕 s] (A n) :=
        measurableSet_Iic.preimage (L.adapted s)
      have hInd := (L.indepIncrements s s' hs).indepSet_of_measurableSet hMe hMa
      have hPos : 0 < P (E ∩ A n) := by
        rw [hInd.measure_inter_eq_mul]
        exact ENNReal.mul_pos hE.ne' ih.ne'
      refine hPos.trans_le (measure_mono ?_)
      intro ω hω
      have h1 : L.X s' ω-L.X s ω < -e := hω.1
      have h2 : L.X s ω ≤ -(n : ℝ)*e := hω.2
      change L.X ((n.succ : ℝ≥0)*t) ω ≤ -(n.succ : ℝ)*e
      simp only [Nat.cast_succ]
      change L.X s' ω ≤ -(n+1 : ℝ)*e
      nlinarith
  obtain ⟨n,hn⟩ := exists_nat_gt (b/e)
  have hn' : b < (n : ℝ)*e := (div_lt_iff₀ he).mp hn
  have hNull : P (A n) = 0 := by
    apply measure_mono_null (t := {ω | ¬ -b ≤ L.X ((n : ℝ≥0)*t) ω})
    · intro ω hw
      have hh : L.X ((n : ℝ≥0)*t) ω ≤ -(n : ℝ)*e := hw
      change ¬ -b ≤ L.X ((n : ℝ≥0)*t) ω
      linarith
    · exact ae_iff.mp (hBound _)
  exact (hA n).ne' hNull

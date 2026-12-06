-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianBVIntegrableEnvelopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:40:26.007721+00:00
-- url     : https://prove2.me/submissions/5a206f70-d5ed-4c50-a9cc-8134961a3c80

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- A single integrable original-measure bound for all Russian rewards in the
bounded-variation source model. This needs no independence of the observation
clock and no change of measure. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (q x : ℝ) (hBV : IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hq : ψ 1 < q) (hq0 : 0 ≤ q) :
    ∃ C : Ω → ℝ, Integrable C P ∧
      ∀ᵐ ω ∂P, ∀ τ : Ω → WithTop ℝ≥0, russianGain X q x τ ω ≤ C ω := by
  rcases hBV with ⟨hd, _, hψ, hsplit, hS, _⟩
  let R : ℝ := Real.exp (ψ 1 - q)
  let G : ℕ → Ω → ℝ := fun n ω => Real.exp (-q * (n : ℝ)) * Real.exp (X n ω)
  let B : Ω → ℝ≥0∞ := fun ω => ∑' n : ℕ, ENNReal.ofReal (G n ω)
  let C : Ω → ℝ := fun ω => Real.exp x + Real.exp d * (B ω).toReal
  have hR0 : 0 ≤ R := Real.exp_nonneg _
  have hR1 : R < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hq)
  have hGpos (n : ℕ) (ω : Ω) : 0 < G n ω :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hGI (n : ℕ) : Integrable (G n) P := by
    have h := (hψ 1 zero_le_one (n : ℝ≥0)).1
    simp only [one_mul] at h
    exact h.const_mul (Real.exp (-q * (n : ℝ)))
  have hE (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (G n ω) ∂P = ENNReal.ofReal (R ^ n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hGI n)
      (Eventually.of_forall (fun ω => (hGpos n ω).le))]
    have hi := (hψ 1 zero_le_one (n : ℝ≥0)).2
    simp only [one_mul, NNReal.coe_natCast] at hi
    change ENNReal.ofReal (∫ ω, Real.exp (-q * (n : ℝ)) * Real.exp (X n ω) ∂P) = _
    rw [integral_const_mul, hi, ← Real.exp_add]
    congr 1
    dsimp [R]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hGm (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (G n ω)) P :=
    (hGI n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hBm : AEMeasurable B P := AEMeasurable.tsum hGm
  have hBfin : (∫⁻ ω, B ω ∂P) ≠ ⊤ := by
    change (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (G n ω) ∂P) ≠ ⊤
    rw [lintegral_tsum hGm]
    simp_rw [hE]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hR0 n)
      (summable_geometric_of_lt_one hR0 hR1)]
    exact ENNReal.ofReal_ne_top
  have hBI := integrable_toReal_of_lintegral_ne_top hBm hBfin
  refine ⟨C, (integrable_const (Real.exp x)).add (hBI.const_mul (Real.exp d)), ?_⟩
  filter_upwards [hsplit, hS, ae_lt_top' hBm hBfin] with ω hsp hs hBω
  have hC0 : 0 < C ω := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
  have hN (n : ℕ) : G n ω ≤ (B ω).toReal := by
    have hb : ENNReal.ofReal (G n ω) ≤ B ω := ENNReal.le_tsum n
    have hc := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hBω.ne).2 hb
    rwa [ENNReal.toReal_ofReal (hGpos n ω).le] at hc
  have hpoint (s : ℝ≥0) : Real.exp (X s ω - q * (s : ℝ)) ≤ C ω := by
    let n := ⌊(s : ℝ)⌋₊
    have hns : (n : ℝ) ≤ s := Nat.floor_le s.2
    have hsn : (s : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (s : ℝ)
    have hns' : (n : ℝ≥0) ≤ s := by exact_mod_cast hns
    have hmono := hs.2 (n : ℝ≥0) s hns'
    have hinc : X s ω - q * (s : ℝ) ≤ d + (-q * (n : ℝ) + X n ω) := by
      rw [hsp s, hsp (n : ℝ≥0)]
      simp only [NNReal.coe_natCast]
      nlinarith [mul_nonneg hd.le (show 0 ≤ (n : ℝ) + 1 - s by linarith),
        mul_nonneg hq0 (show 0 ≤ (s : ℝ) - n by linarith)]
    calc
      Real.exp (X s ω - q * (s : ℝ)) ≤ Real.exp (d + (-q * (n : ℝ) + X n ω)) :=
        Real.exp_le_exp.mpr hinc
      _ = Real.exp d * G n ω := by simp only [Real.exp_add, G]
      _ ≤ C ω := (mul_le_mul_of_nonneg_left (hN n) (Real.exp_nonneg _)).trans
        (le_add_of_nonneg_left (Real.exp_nonneg _))
  intro τ
  unfold russianGain
  split
  · exact hC0.le
  · rename_i t _
    have hlog : Real.exp (Real.log (C ω)) = C ω := Real.exp_log hC0
    have hs0 : Real.exp x ≤ C ω :=
      le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
    have hx0 : x ≤ Real.log (C ω) := by
      apply Real.exp_le_exp.mp
      rwa [hlog]
    have hsup : pathSupAt X (↑t : WithTop ℝ≥0) ω ≤ q * (t : ℝ) + Real.log (C ω) := by
      unfold pathSupAt
      apply csSup_le
      · exact ⟨X 0 ω, 0, WithTop.coe_le_coe.mpr bot_le, rfl⟩
      · rintro _ ⟨s, hst, rfl⟩
        have hst' : s ≤ t := WithTop.coe_le_coe.mp hst
        have hh : X s ω - q * (s : ℝ) ≤ Real.log (C ω) := by
          apply Real.exp_le_exp.mp
          rw [hlog]
          exact hpoint s
        have hm := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from by exact_mod_cast hst') hq0
        linarith
    have hmx : max x (pathSupAt X (↑t : WithTop ℝ≥0) ω) ≤
        q * (t : ℝ) + Real.log (C ω) :=
      max_le (hx0.trans (le_add_of_nonneg_left (mul_nonneg hq0 t.2))) hsup
    rw [← hlog]
    apply Real.exp_le_exp.mpr
    linarith

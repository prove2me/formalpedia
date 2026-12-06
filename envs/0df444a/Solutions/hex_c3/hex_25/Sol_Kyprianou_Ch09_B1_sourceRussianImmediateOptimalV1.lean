-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianImmediateOptimalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:30:03.680724+00:00
-- url     : https://prove2.me/submissions/c4b8e3d7-c6dd-4a5f-998e-de5fd3bf7295

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

open Kyprianou.Ch09.B1

/-- If the discount is at least the upward drift, zero is optimal in the
source Russian-option stopping problem. No atomlessness or scale
assumptions are needed for this pathwise argument. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (q x : ℝ) (hBV : IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hq : d ≤ q) (hx : 0 ≤ x) :
    russianValue P F X q x = Real.exp x ∧
      (∫ ω, russianGain X q x (fun _ => 0) ω ∂P) = Real.exp x := by
  rcases hBV with ⟨hd, _, _, hsplit, hS, _⟩
  have hpath : ∀ᵐ ω ∂P, X 0 ω = 0 ∧
      ∀ t : ℝ≥0, X t ω ≤ d * (t : ℝ) := by
    filter_upwards [hsplit, hS] with ω hsplitω hSω
    rcases hSω with ⟨hszero, hmono⟩
    constructor
    · simpa [hszero] using hsplitω 0
    · intro t
      have hs : 0 ≤ S t ω := by simpa [hszero] using hmono 0 t bot_le
      rw [hsplitω t]
      exact sub_le_self _ hs
  have h0 : ∀ᵐ ω ∂P, russianGain X q x (fun _ => 0) ω = Real.exp x := by
    filter_upwards [hpath] with ω hω
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (0 : ℝ≥0)} = {0} := by
      ext s
      change (s : WithTop ℝ≥0) ≤ (↑(0 : ℝ≥0) : WithTop ℝ≥0) ↔ s ∈ ({0} : Set ℝ≥0)
      rw [WithTop.coe_le_coe, Set.mem_singleton_iff]
      exact ⟨fun hs => le_antisymm hs bot_le, fun hs => hs.le⟩
    change Real.exp (-q * ((0 : ℝ≥0) : ℝ) +
      max x (pathSupAt X (↑(0 : ℝ≥0)) ω)) = Real.exp x
    have he : pathSupAt X (↑(0 : ℝ≥0) : WithTop ℝ≥0) ω = 0 := by
      unfold pathSupAt
      rw [hset, Set.image_singleton, csSup_singleton, hω.1]
    rw [he]
    simp [max_eq_left hx]
  have hint0 : (∫ ω, russianGain X q x (fun _ => 0) ω ∂P) = Real.exp x :=
    (integral_congr_ae h0).trans (by simp)
  have hbound (τ : Ω → WithTop ℝ≥0) :
      (∫ ω, russianGain X q x τ ω ∂P) ≤ Real.exp x := by
    by_cases hint : Integrable (russianGain X q x τ) P
    · have hle : ∀ᵐ ω ∂P, russianGain X q x τ ω ≤ Real.exp x := by
        filter_upwards [hpath] with ω hω
        unfold russianGain
        split
        · exact (Real.exp_pos x).le
        · rename_i t ht
          have hsup : pathSupAt X (↑t : WithTop ℝ≥0) ω ≤ d * (t : ℝ) := by
            unfold pathSupAt
            apply csSup_le
            · exact ⟨X 0 ω, 0, WithTop.coe_le_coe.mpr bot_le, rfl⟩
            · rintro _ ⟨s, hs, rfl⟩
              have hst : s ≤ t := WithTop.coe_le_coe.mp hs
              exact (hω.2 s).trans
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hd.le)
          have htd : d * (t : ℝ) ≤ q * (t : ℝ) :=
            mul_le_mul_of_nonneg_right hq t.2
          apply Real.exp_le_exp.mpr
          have hqt : 0 ≤ q * (t : ℝ) :=
            mul_nonneg (hd.le.trans hq) t.2
          have hmax : max x (pathSupAt X (↑t : WithTop ℝ≥0) ω) ≤
              x + q * (t : ℝ) := by
            exact max_le (by linarith) (by linarith)
          linarith
      simpa using integral_mono_ae hint (integrable_const (Real.exp x)) hle
    · rw [integral_undef hint]
      exact (Real.exp_pos x).le
  have hwitness : Real.exp x ∈ {z : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
      AdmissibleFiniteStop P F τ ∧ z = ∫ ω, russianGain X q x τ ω ∂P} := by
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, hint0.symm⟩
    · intro t
      have hset : {ω : Ω | (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Set.univ := by
        apply Set.eq_univ_of_forall
        intro ω
        exact WithTop.coe_le_coe.mpr bot_le
      rw [hset]
      exact @MeasurableSet.univ Ω (F t)
    · exact Eventually.of_forall (fun _ => by simp)
  have hupper : ∀ z ∈ {z : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
      AdmissibleFiniteStop P F τ ∧ z = ∫ ω, russianGain X q x τ ω ∂P},
      z ≤ Real.exp x := by
    rintro z ⟨τ, _, rfl⟩
    exact hbound τ
  have hbounded : BddAbove {z : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
      AdmissibleFiniteStop P F τ ∧ z = ∫ ω, russianGain X q x τ ω ∂P} :=
    ⟨Real.exp x, hupper⟩
  refine ⟨?_, hint0⟩
  unfold russianValue
  exact le_antisymm (csSup_le ⟨_, hwitness⟩ hupper)
    (le_csSup hbounded hwitness)


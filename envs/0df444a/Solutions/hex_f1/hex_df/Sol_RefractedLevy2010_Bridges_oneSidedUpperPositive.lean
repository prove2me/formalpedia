-- Prove2me | solution 1 for RefractedLevy2010.Bridges.oneSidedUpperPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:49:41.965173+00:00
-- url     : https://prove2.me/submissions/1c03201a-35e8-4a8b-9bd1-8f5321010eda

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_75.hex_b9.Thm_RefractedLevy2010_theorem4
import Theorems.hex_05.hex_6b.Thm_RefractedLevy2010_Bridges_refractedSpatialShift
import Theorems.hex_e1.hex_d8.Thm_RefractedLevy2010_Bridges_exitValueExhaustion
import Theorems.hex_86.hex_33.Thm_RefractedLevy2010_Bridges_upperClockExhaustion
import Theorems.hex_c9.hex_32.Thm_RefractedLevy2010_Bridges_actualTranslatedScaleNumerator
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hxa : x ≤ a) (hba : b ≤ a) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    exitValue P q (upper U a) Set.univ = h V δ b p x / h V δ b p a := by
  letI := X.isProbability
  let c (n : ℕ) : ℝ := (n : ℝ)+(|a|+|b|+|x|+1)
  have hC : Tendsto c atTop atTop :=
    tendsto_atTop_add_const_right atTop (|a|+|b|+|x|+1) tendsto_natCast_atTop_atTop
  have hMc : Monotone c := by
    intro i j hj
    exact add_le_add_left (by exact_mod_cast hj : (i : ℝ) ≤ j) _
  have hc0 (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hcB (n : ℕ) : 0 ≤ c n+b := by
    dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n,neg_abs_le b,abs_nonneg x,abs_nonneg a]
  have hcX (n : ℕ) : 0 ≤ x+c n := by
    dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n,neg_abs_le x,abs_nonneg b,abs_nonneg a]
  have hca (n : ℕ) : 0 < a+c n := by
    dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n,neg_abs_le a,abs_nonneg b,abs_nonneg x]
  let T := upper U a
  let Kn (n : ℕ) := lower U (-c n)
  let U' (t : ℝ≥0) (ω : Ω) := -U t ω
  have hK (n : ℕ) (ω : Ω) : upper U' (c n) ω = Kn n ω := by
    have he (t : ℝ≥0) : c n < U' t ω ↔ U t ω < -c n := by
      dsimp [U']; constructor <;> intro H <;> linarith
    simp only [Kn,lower,upper,he]
  have hUR (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => U' s ω) (Ici t) t :=
    (hU.2.1.2.1 ω t).neg
  have hUL (ω : Ω) (t : ℝ≥0) (ht : 0 < t) : ∃ v, Tendsto (fun s => U' s ω) (𝓝[<] t) (𝓝 v) := by
    obtain ⟨v,hv⟩ := hU.2.1.2.2 ω t ht
    exact ⟨-v,hv.neg⟩
  obtain ⟨hm,hS⟩ := Bridges.upperClockExhaustion U' hUR hUL c hMc hC (fun _ => ⊤)
  simp only [min_top_left,hK] at hm hS
  have hTm : Measurable T := by
    have h := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1
    exact h.measurable.mono h.measurableSpace_le le_rfl
  have hKn (n : ℕ) : Measurable (Kn n) := by
    have h := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 (-c n)).2
    exact h.measurable.mono h.measurableSpace_le le_rfl
  have hExit := Bridges.exitValueExhaustion P q hq.le T hTm Kn hKn hm hS
  have hex (n : ℕ) : exitValue P q T {ω | T ω < Kn n ω} =
      w W V δ (b+c n) (x+c n) 0 / w W V δ (b+c n) (a+c n) 0 := by
    let Z (t : ℝ≥0) (ω : Ω) := U t ω+c n
    have hZ := Bridges.refractedSpatialShift X δ b x (c n) U hU
    have hZa : upper Z (a+c n) = T := (hZ.2.1 a).1
    have hZl : lower Z 0 = Kn n := by simpa only [neg_add_cancel,Kn] using (hZ.2.1 (-c n)).2
    have h := (RefractedLevy2010.theorem4 X hcomplete δ hδ (b+c n) (x+c n) Z hZ.1 q hq.le W V hW hV
      (a+c n) (hca n) (hcX n) (by linarith) (by simpa only [add_comm] using hcB n) (by linarith)).1
    rwa [hZa,hZl] at h
  have hXno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hWc (n : ℕ) := Bridges.scalePositiveOnInterior X hXno q hq.le W hW _ (hc0 n)
  have hNumer := Bridges.actualTranslatedScaleNumerator X δ b q p hδ hq hp W V hW hV c hC hc0 hcB
  have hVp := (Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).2.2
  have hp0 := hp.1.1
  have hha : 0 < h V δ b p a := by
    unfold h
    exact (Real.exp_pos _).trans_le (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hδ.1.le hp0) (intervalIntegral.integral_nonneg hba fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (hVp _))))
  have hRat := (hNumer x).div (hNumer a) hha.ne'
  have hE (n : ℕ) :
      w W V δ (b+c n) (x+c n) 0/W (c n)/(w W V δ (b+c n) (a+c n) 0/W (c n)) =
        exitValue P q T {ω | T ω < Kn n ω} := by
    rw [div_div_div_cancel_right₀ (hWc n).ne',hex]
  exact tendsto_nhds_unique hExit (hRat.congr hE)

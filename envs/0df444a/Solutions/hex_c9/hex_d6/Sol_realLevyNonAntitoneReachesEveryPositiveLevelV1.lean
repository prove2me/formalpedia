-- Prove2me | solution 1 for realLevyNonAntitoneReachesEveryPositiveLevelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:33:15.769029+00:00
-- url     : https://prove2.me/submissions/1096c2ca-c61e-475f-b8a3-da885f7fddff

import Mathlib.Tactic
import Theorems.hex_54.hex_7b.Thm_Kyprianou_Ch06_WorkerC_nonpositiveLevyAntitone
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hNot : ¬ ∀ᵐ w ∂P, Antitone (fun t => X t w))
    (x : ℝ) : ∃ t : NNReal, 0 < t ∧ 0 < P {w | x < X t w} := by
  classical
  let Y (t : NNReal) (w : Ω) := if t = 0 then 0 else X t w
  have hYm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0
    · simp [Y,ht]
    · simpa [Y,ht] using hX.1 t
  obtain ⟨F,hNat⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P Y hYm
  have hI := completedNaturalFiltrationFutureRectanglesV1 P F X hX hNat
  have hSome : ∃ t : NNReal, 0 < P {w | 0 < X t w} := by
    by_contra! he
    exact hNot (Kyprianou.Ch06.WorkerC.nonpositiveLevyAntitone P (fun t => F t) X hX hI
      (fun t => le_antisymm (he t) bot_le))
  obtain ⟨t,ht⟩ := hSome
  have ht0 : 0 < t := by
    by_contra! hn
    have ht' : t = 0 := le_antisymm hn bot_le
    subst t
    have he : P {w | 0 < X 0 w} = 0 := by
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [hX.2.1] with w h0
      apply propext
      change 0 < X 0 w ↔ False
      simp [h0]
    exact (lt_irrefl _ (he ▸ ht))
  have hAt (s : NNReal) (hs : s ≠ 0) : Measurable[F s] (X s) := by
    simpa only [Y,hs,↓reduceIte] using
      Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P Y F hNat s
  let d (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hMargin : ∃ n : ℕ, 0 < P {w | d n < X t w} := by
    by_contra! hh
    have hsub : {w | 0 < X t w} ⊆ ⋃ n : ℕ, {w | d n < X t w} := by
      intro w hw
      change 0 < X t w at hw
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hw
      exact mem_iUnion.mpr ⟨n,hn⟩
    have hz : P (⋃ n : ℕ, {w | d n < X t w}) = 0 := by
      apply measure_iUnion_null
      intro n
      exact le_antisymm (hh n) bot_le
    exact (not_le_of_gt ht) ((measure_mono hsub).trans (le_of_eq hz))
  obtain ⟨k,hk⟩ := hMargin
  let e := d k
  have he : 0 < e := hd k
  have hN (n : ℕ) : 0 < P {w | ((n:ℝ)+1) * e < X (((n:NNReal)+1)*t) w} := by
    induction n with
    | zero => simpa [e] using hk
    | succ n hn =>
      let s : NNReal := ((n:NNReal)+1)*t
      have hs0 : 0 < s := mul_pos (by positivity : 0 < (n:NNReal)+1) ht0
      let A : Fin 1 → Set ℝ := fun _ => Ioi e
      let B : Set Ω := {w | ((n:ℝ)+1)*e < X s w}
      have hBm : MeasurableSet[F s] B := measurableSet_lt measurable_const (hAt s hs0.ne')
      have hRect := hI s 1 (fun _ => t) A B (fun _ => measurableSet_Ioi) hBm
      have hRect' : P {w | w ∈ B ∧ e < X (s+t) w - X s w} =
          P B * P {w | e < X t w} := by
        simpa only [A,Fin.forall_fin_one,mem_Ioi] using hRect
      have hs : s+t = (((n+1:ℕ):NNReal)+1)*t := by
        simp only [s,Nat.cast_add,Nat.cast_one]; ring
      have hsub : {w | w ∈ B ∧ e < X (s+t) w - X s w} ⊆
          {w | ((((n+1:ℕ):ℝ)+1) * e < X ((((n+1:ℕ):NNReal)+1)*t) w)} := by
        intro w hw
        have h1 : ((n:ℝ)+1)*e < X s w := hw.1
        have h2 := hw.2
        rw [hs] at h2
        change ((((n+1:ℕ):ℝ)+1) * e < X ((((n+1:ℕ):NNReal)+1)*t) w)
        push_cast at h2 ⊢
        linarith
      apply lt_of_lt_of_le _ (measure_mono hsub)
      rw [hRect']
      exact bot_lt_iff_ne_bot.mpr (mul_ne_zero hn.ne' hk.ne')
  obtain ⟨n,hn⟩ := exists_nat_gt (x / e)
  have hn' : x < ((n:ℝ)+1)*e :=
    (div_lt_iff₀ he).mp (hn.trans (lt_add_one _))
  refine ⟨((n:NNReal)+1)*t,mul_pos (by positivity) ht0,?_⟩
  exact (hN n).trans_le (measure_mono (fun w hw => hn'.trans hw))

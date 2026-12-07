-- Prove2me | solution 2 for Kyprianou.Ch10.Grey.integer_stabilization_from_small_changes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:18:11.119761+00:00
-- url     : https://prove2.me/submissions/a83342a6-8887-443d-b207-130304c8339f

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℝ≥0∞)
    (hMono : ∀ᵐ w ∂P, Monotone (fun n => Z n w))
    (e : ℕ → ℝ≥0∞) (hE : Tendsto e atTop (nhds 0))
    (hDiff : ∀ n k : ℕ, n ≤ k → P {w | Z n w ≠ Z k w} ≤ e n) :
    ∀ᵐ w ∂P, ∃ n : ℕ, ∀ k ≥ n, Z k w = Z n w := by
  let A (n k : ℕ) := {w | n ≤ k ∧ Z n w ≠ Z k w}
  let E (n : ℕ) := ⋃ k, A n k
  have hAcc (n k : ℕ) : P (accumulate (A n) k) ≤ e n := by
    by_cases hk : n ≤ k
    · have he : accumulate (A n) k =ᵐ[P] {w | Z n w ≠ Z k w} := by
        filter_upwards [hMono] with w hw
        apply propext
        constructor
        · intro h
          obtain ⟨j,hj,hJ⟩ := mem_accumulate.mp h
          exact ne_of_lt ((lt_of_le_of_ne (hw hJ.1) hJ.2).trans_le (hw hj))
        · intro h
          exact mem_accumulate.mpr ⟨k,le_rfl,hk,h⟩
      rw [measure_congr he]
      exact hDiff n k hk
    · have H : accumulate (A n) k = ∅ := by
        ext w
        simp only [mem_accumulate,Set.mem_empty_iff_false,iff_false,not_exists]
        intro j hj
        exact hk (hj.2.1.trans hj.1)
      rw [H,measure_empty]
      exact zero_le
  have hEn (n : ℕ) : P (E n) ≤ e n := by
    change P (⋃ k, A n k) ≤ e n
    rw [measure_iUnion_eq_iSup_accumulate]
    exact iSup_le (hAcc n)
  have hNull : P (⋂ n, E n) = 0 := by
    apply le_antisymm ?_ zero_le
    exact ge_of_tendsto hE (Eventually.of_forall fun n =>
      (measure_mono (iInter_subset E n)).trans (hEn n))
  have hGood : ∀ᵐ w ∂P, w ∉ ⋂ n, E n := by
    rw [ae_iff,show {w | ¬ w ∉ ⋂ n, E n} = ⋂ n, E n by ext; simp]
    exact hNull
  filter_upwards [hGood] with w hw
  obtain ⟨n,hn⟩ : ∃ n, w ∉ E n := by simpa only [mem_iInter,not_forall] using hw
  refine ⟨n,fun k hk => ?_⟩
  by_contra h
  exact hn (mem_iUnion.mpr ⟨k,hk,Ne.symm h⟩)

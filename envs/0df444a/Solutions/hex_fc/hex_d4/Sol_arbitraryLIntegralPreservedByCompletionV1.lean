-- Prove2me | solution 1 for arbitraryLIntegralPreservedByCompletionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:12:46.806135+00:00
-- url     : https://prove2.me/submissions/b55ef390-e7d7-43cf-b662-23a75faf413f

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) (f : Omega → ENNReal) :
    (∫⁻ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫⁻ w, f w ∂P := by
  classical
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  apply le_antisymm
  · conv_lhs => rw [lintegral_def]
    apply iSup_le
    intro h
    apply iSup_le
    intro hh
    have hN : NullMeasurable (fun w : Omega => h w) P := fun B hB => h.measurable hB
    obtain ⟨g,hgm,hEq⟩ := hN.aemeasurable
    obtain ⟨N,hNsub,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hEq)
    let g' (w : Omega) := if w ∈ N then 0 else g w
    have hg' : Measurable g' := Measurable.ite hNm measurable_const hgm
    have hle (w : Omega) : g' w ≤ f w := by
      by_cases hw : w ∈ N
      · simp [g',hw]
      · have he : h w = g w := by
          by_contra! hn
          exact hw (hNsub hn)
        rw [show g' w = g w from if_neg hw,← he]
        exact hh w
    have hNae : ∀ᵐ w : Omega ∂P, w ∉ N := by
      rw [ae_iff]
      simpa using hN0
    have hEqP : (fun w : Omega => h w) =ᵐ[P] g' := by
      filter_upwards [hEq,hNae] with w he hn
      exact he.trans (if_neg hn).symm
    have hEqC : (fun w : NullMeasurableSpace Omega P => h w) =ᵐ[P.completion] fun w => g' w := hEqP
    calc
      _ = ∫⁻ w : NullMeasurableSpace Omega P, h w ∂P.completion :=
        (h.lintegral_eq_lintegral P.completion).symm
      _ = ∫⁻ w : NullMeasurableSpace Omega P, g' w ∂P.completion := lintegral_congr_ae hEqC
      _ = ∫⁻ w : Omega, g' w ∂P := by
        have h := lintegral_map (μ := P.completion) hg' hpi
        rw [hmap] at h
        exact h.symm
      _ ≤ _ := lintegral_mono hle
  · have h := lintegral_map_le (μ := P.completion) f pi
    rw [hmap] at h
    exact h

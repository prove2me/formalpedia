-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.supResidualGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:39:08.472406+00:00
-- url     : https://prove2.me/submissions/e5aa32f3-8079-48c1-98b3-3b514af3e777

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact
import Theorems.hex_af.hex_36.Thm_Kyprianou_Ch09_AppellLane_splitSupAtWeakContact
set_option autoImplicit false
open Set
open scoped NNReal

/-- The suffix snapshot lies below the full maximum, with equality once the
stopping time is the actual first weak passage before the sampled horizon. -/
theorem solution (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hG : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t))
    (f : ℝ≥0 → ℝ) (hf : f 0 = 0)
    (hRC : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddAbove (f '' Iic t))
    (t T : ℝ≥0) (ht : t ≤ T) :
    let D := fun s : ℝ≥0 => f (t+s) - f t
    let S := G (f,(T : WithTop ℝ≥0))
    let R := f t + G (D,((T-t : ℝ≥0) : WithTop ℝ≥0))
    R ≤ S ∧ ∀ a : ℝ,
      sInf {v : WithTop ℝ≥0 | ∃ s : ℝ≥0, a ≤ f s ∧ v = (s : WithTop ℝ≥0)} =
        (t : WithTop ℝ≥0) → R = S := by
  intro D S R
  have hD0 : D 0 = 0 := by simp [D]
  have hDRC (s : ℝ≥0) : ContinuousWithinAt D (Ici s) s := by
    exact (((hRC (t+s)).comp
      ((continuous_const.add continuous_id).continuousWithinAt)
      (fun _ hu => add_le_add_right hu t)).sub continuousWithinAt_const)
  have hDB (u : ℝ≥0) : BddAbove (D '' Iic u) := by
    obtain ⟨b, hb⟩ := hB (t+u)
    refine ⟨b - f t, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact sub_le_sub_right (hb ⟨t+s, add_le_add_right hs t, rfl⟩) _
  have hS : S = sSup (f '' Iic T) := hG f hf hRC hB T
  have hR : R = f t + sSup (D '' Iic (T-t)) := by
    dsimp only [R]
    rw [hG D hD0 hDRC hDB]
  rw [hS,hR]
  constructor
  · apply le_sub_iff_add_le'.mp
    refine csSup_le (s := D '' Iic (T-t)) ⟨D 0,0,show (0 : ℝ≥0) ≤ T-t from zero_le,rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    apply sub_le_sub_right
    apply le_csSup (hB T)
    exact ⟨t+s,(add_le_add_right hs t).trans_eq (add_tsub_cancel_of_le ht),rfl⟩
  · intro a hτ
    have hc := Kyprianou.Ch09.AppellLane.finiteWeakContact f a t (hRC t) hτ
    have hb (s : ℝ≥0) (hs : s < t) : f s < a := by
      by_contra! h
      have hv : (t : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := by
        rw [← hτ]
        exact sInf_le ⟨s,h,rfl⟩
      exact hs.not_ge (WithTop.coe_le_coe.mp hv)
    have hT : t+(T-t) = T := add_tsub_cancel_of_le ht
    have hB' : BddAbove (f '' Iic (t+(T-t))) := by rw [hT]; exact hB T
    exact (by simpa [hT,D] using
      (Kyprianou.Ch09.AppellLane.splitSupAtWeakContact f a t (T-t) hc hb hB').symm)

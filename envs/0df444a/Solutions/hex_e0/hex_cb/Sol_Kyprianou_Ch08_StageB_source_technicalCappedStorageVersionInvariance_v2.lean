-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_technicalCappedStorageVersionInvariance_v2
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-11-30T16:39:06.296102+00:00
-- url     : https://prove2.me/submissions/bc04c200-c825-4d12-b5ba-9720d53d0c2e

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
open scoped NNReal ENNReal
set_option autoImplicit false

-- Disproof of `Kyprianou.Ch08.StageB.technicalCappedStorageVersionInvariance`.
--
-- Counterexample.  Take the probability space (Omega = R, P = Dirac at 0) and the constant
-- input i(t, omega) = 2.  Two capped storages with initial = 1 and capacity = 3 exist for
-- this input:
--   * S: the upper regulator is 0 before time 3 and 3 from time 3 on, so the workload is 3
--     before time 3 and 0 afterwards; it empties at time 3.
--   * T: the upper regulator is 0 before time 2 and 1 from time 2 on, so the workload is 3
--     before time 2 and 2 afterwards; it never empties and its emptying time is +inf.
-- Both are legitimate `CappedStorage` objects for the *same* input, so the asserted
-- invariance of the discounted emptying time must equate exp(-3) with 0, which is absurd.

theorem solution : ¬ Kyprianou.Ch08.StageB.technicalCappedStorageVersionInvariance := by
  intro h
  -- the common input: the constant path of height 2
  let i : ℝ≥0 → ℝ → ℝ := fun _ _ => 2
  -- first storage: the upper regulator releases the whole workload at time 3
  let W3 : ℝ≥0 → ℝ → ℝ := fun t _ => if t < 3 then (3 : ℝ) else 0
  let U3 : ℝ≥0 → ℝ → ℝ := fun t _ => if t < 3 then (0 : ℝ) else 3
  -- second storage: the upper regulator releases one unit at time 2, so the workload settles
  -- at 2 and never empties
  let W2 : ℝ≥0 → ℝ → ℝ := fun t _ => if t < 2 then (3 : ℝ) else 2
  let U2 : ℝ≥0 → ℝ → ℝ := fun t _ => if t < 2 then (0 : ℝ) else 1
  let hS : Kyprianou.Ch08.CappedStorage (MeasureTheory.Measure.dirac (0 : ℝ)) i 1 3 := by
    refine
      { nonnegativeInitial := by norm_num
        initialWithinCapacity := by norm_num
        good := Set.univ
        goodMeasurable := MeasurableSet.univ
        goodAlmostSure := Filter.Eventually.of_forall (fun ω => Set.mem_univ ω)
        goodCadlag := ?_
        workload := W3
        lowerRegulator := fun _ _ => (0 : ℝ)
        upperRegulator := U3
        workloadMeasurable := fun _ => ?_
        lowerMeasurable := fun _ => ?_
        upperMeasurable := fun _ => ?_
        lowerInitiallyZero := ?_
        upperInitiallyZero := ?_
        balance := ?_
        range := ?_
        lowerMonotone := ?_
        upperMonotone := ?_
        lowerContact := ?_
        upperContact := ?_ }
    · intro ω _
      constructor
      · intro t
        exact continuousAt_const.continuousWithinAt
      · intro t _
        refine ⟨2, ?_⟩
        exact continuousAt_const.tendsto.mono_left
          (nhdsWithin_le_nhds (a := t) (s := Set.Iio t))
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · intro ω _
      rfl
    · intro ω _
      simp [U3]
    · intro t ω _
      by_cases ht : t < 3 <;> simp [W3, U3, i, ht] <;> norm_num
    · intro t ω _
      by_cases ht : t < 3 <;> simp [W3, ht] <;> norm_num
    · intro ω _ s t _
      show (0 : ℝ) ≤ (0 : ℝ)
      exact le_rfl
    · intro ω _ s t hst
      by_cases hs : s < 3
      · by_cases ht : t < 3 <;> simp [U3, hs, ht]
      · have ht : ¬ (t < 3) := fun ht => absurd (lt_of_le_of_lt hst ht) hs
        simp [U3, hs, ht]
    · intro ω _ s t _ _
      show (0 : ℝ) = (0 : ℝ)
      rfl
    · intro ω _ s t hst hp
      by_cases hs : s < 3
      · exfalso
        have hle := hp s (le_refl s) hst
        simp [W3, hs] at hle
      · have ht : ¬ (t < 3) := fun ht => absurd (lt_of_le_of_lt hst ht) hs
        simp [U3, hs, ht]
  let hT : Kyprianou.Ch08.CappedStorage (MeasureTheory.Measure.dirac (0 : ℝ)) i 1 3 := by
    refine
      { nonnegativeInitial := by norm_num
        initialWithinCapacity := by norm_num
        good := Set.univ
        goodMeasurable := MeasurableSet.univ
        goodAlmostSure := Filter.Eventually.of_forall (fun ω => Set.mem_univ ω)
        goodCadlag := ?_
        workload := W2
        lowerRegulator := fun _ _ => (0 : ℝ)
        upperRegulator := U2
        workloadMeasurable := fun _ => ?_
        lowerMeasurable := fun _ => ?_
        upperMeasurable := fun _ => ?_
        lowerInitiallyZero := ?_
        upperInitiallyZero := ?_
        balance := ?_
        range := ?_
        lowerMonotone := ?_
        upperMonotone := ?_
        lowerContact := ?_
        upperContact := ?_ }
    · intro ω _
      constructor
      · intro t
        exact continuousAt_const.continuousWithinAt
      · intro t _
        refine ⟨2, ?_⟩
        exact continuousAt_const.tendsto.mono_left
          (nhdsWithin_le_nhds (a := t) (s := Set.Iio t))
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · intro ω _
      rfl
    · intro ω _
      simp [U2]
    · intro t ω _
      by_cases ht : t < 2 <;> simp [W2, U2, i, ht] <;> norm_num
    · intro t ω _
      by_cases ht : t < 2 <;> simp [W2, ht] <;> norm_num
    · intro ω _ s t _
      show (0 : ℝ) ≤ (0 : ℝ)
      exact le_rfl
    · intro ω _ s t hst
      by_cases hs : s < 2
      · by_cases ht : t < 2 <;> simp [U2, hs, ht]
      · have ht : ¬ (t < 2) := fun ht => absurd (lt_of_le_of_lt hst ht) hs
        simp [U2, hs, ht]
    · intro ω _ s t _ _
      show (0 : ℝ) = (0 : ℝ)
      rfl
    · intro ω _ s t hst hp
      by_cases hs : s < 2
      · exfalso
        have hle := hp s (le_refl s) hst
        simp [W2, hs] at hle
      · have ht : ¬ (t < 2) := fun ht => absurd (lt_of_le_of_lt hst ht) hs
        simp [U2, hs, ht]
  -- the second storage never empties: its workload is bounded below by 2
  have hτT : Kyprianou.Ch08.cappedEmptyingTime hT (0 : ℝ) = (⊤ : WithTop ℝ≥0) := by
    have hwork : ∀ (u : ℝ≥0) (ω : ℝ), hT.workload u ω = W2 u ω := by
      intro u ω
      dsimp [hT]
    have hemp : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ hT.workload u 0 ≤ 0}
        = (∅ : Set (WithTop ℝ≥0)) := by
      apply Set.ext
      intro t
      constructor
      · rintro ⟨u, hu0, hut, hle⟩
        rw [hwork] at hle
        have hpos : (0 : ℝ) < (if u < 2 then (3 : ℝ) else 2) := by
          by_cases hu : u < 2 <;> simp [hu] <;> norm_num
        exact (not_le_of_gt hpos) hle
      · intro ht
        simp at ht
    unfold Kyprianou.Ch08.cappedEmptyingTime Kyprianou.Ch08.tauWeakBelow
    rw [hemp, WithTop.sInf_empty]
  -- the first storage empties at a finite time, hence its emptying time is not +inf
  have hτS : Kyprianou.Ch08.cappedEmptyingTime hS (0 : ℝ) ≠ (⊤ : WithTop ℝ≥0) := by
    intro htop
    have hwork : ∀ (u : ℝ≥0) (ω : ℝ), hS.workload u ω = W3 u ω := by
      intro u ω
      dsimp [hS]
    have hnot : ¬ ({t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ hS.workload u 0 ≤ 0}
        ⊆ ({⊤} : Set (WithTop ℝ≥0))) := by
      intro hsub
      have hmem : (3 : WithTop ℝ≥0)
          ∈ {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ hS.workload u 0 ≤ 0} := by
        refine ⟨3, by norm_num, rfl, ?_⟩
        rw [hwork]
        simp [W3]
      have h3 : (3 : WithTop ℝ≥0) ∈ ({⊤} : Set (WithTop ℝ≥0)) := hsub hmem
      simp at h3
    have hbb : BddBelow {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ hS.workload u 0 ≤ 0} := by
      refine ⟨(0 : WithTop ℝ≥0), ?_⟩
      intro t ht
      rcases ht with ⟨u, hu0, hut, _⟩
      rw [← hut]
      exact WithTop.coe_le_coe.mpr (le_of_lt hu0)
    unfold Kyprianou.Ch08.cappedEmptyingTime Kyprianou.Ch08.tauWeakBelow at htop
    rw [WithTop.sInf_eq hnot hbb] at htop
    cases htop
  -- the discounted emptying times differ: one is a strictly positive number, the other is 0
  have hIntS : (∫ ω, Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hS ω)
      ∂(MeasureTheory.Measure.dirac (0 : ℝ)))
      = Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hS (0 : ℝ)) := by
    rw [MeasureTheory.integral_dirac]
  have hIntT : (∫ ω, Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hT ω)
      ∂(MeasureTheory.Measure.dirac (0 : ℝ)))
      = Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hT (0 : ℝ)) := by
    rw [MeasureTheory.integral_dirac]
  have hdiscS : Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hS (0 : ℝ)) ≠ 0 := by
    intro hz
    unfold Kyprianou.Ch08.discountedAt at hz
    have htop : Kyprianou.Ch08.cappedEmptyingTime hS (0 : ℝ) = (⊤ : WithTop ℝ≥0) := by
      cases ht : Kyprianou.Ch08.cappedEmptyingTime hS (0 : ℝ) with
      | top => rfl
      | coe t =>
        have hz' : Real.exp (-1 * (t : ℝ)) = 0 := by
          simpa [Kyprianou.Ch08.discountedAt, ht] using hz
        exact False.elim (absurd hz' (ne_of_gt (Real.exp_pos _)))
    exact absurd htop hτS
  have hdiscT : Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hT (0 : ℝ)) = 0 := by
    rw [hτT]
    simp [Kyprianou.Ch08.discountedAt]
  -- instantiate the obligation with the two storages and the common input
  have hEq := h ℝ (MeasureTheory.Measure.dirac (0 : ℝ)) i i 1 3 1
    (by norm_num) (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall (fun ω t => rfl)) hS hT
  have hEq' : Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hS (0 : ℝ))
      = Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hT (0 : ℝ)) := by
    calc Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hS (0 : ℝ))
        = (∫ ω, Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hS ω)
            ∂(MeasureTheory.Measure.dirac (0 : ℝ))) := hIntS.symm
      _ = (∫ ω, Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hT ω)
            ∂(MeasureTheory.Measure.dirac (0 : ℝ))) := hEq
      _ = Kyprianou.Ch08.discountedAt 1 (Kyprianou.Ch08.cappedEmptyingTime hT (0 : ℝ)) := hIntT
  exact absurd (hEq'.trans hdiscT) hdiscS

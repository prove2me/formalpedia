-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ladderBoundedSupremumZeroOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:36:20.158705+00:00
-- url     : https://prove2.me/submissions/201d5d2e-1eec-49fe-be5d-2a1d418b1096

import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Probability.Independence.ZeroOne
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    P bounded = 0 ∨ P bounded = 1 := by
  classical
  dsimp only
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let S := insert 0 D
  have hSc : S.Countable := hDc.insert 0
  have hSd : Dense S := hDd.mono (Set.subset_insert _ _)
  letI : Countable S := hSc.to_subtype
  letI : Nonempty S := ⟨⟨0, Set.mem_insert _ _⟩⟩
  obtain ⟨d, hd⟩ := exists_surjective_nat S
  let C (m n : Nat) : Set Omega := {w | ∀ i : Fin n, X (d i.val).val w ≤ (m : Real)}
  let U (s : NNReal) (m n : Nat) : Set Omega :=
    {w | ∀ i : Fin n, X (s + (d i.val).val) w - X s w ≤ (m : Real)}
  let E (A : Nat → Nat → Set Omega) := ⋃ m, ⋂ n, A m n
  have hDenseBound (f : NNReal → Real)
      (hr : ∀ t, ContinuousWithinAt f (Ici t) t) :
      BddAbove (Set.range f) ↔ ∃ m : Nat, ∀ i : Nat, f (d i).val ≤ (m : Real) := by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨m, hm⟩ := exists_nat_gt b
      exact ⟨m, fun i => (hb ⟨(d i).val, rfl⟩).trans hm.le⟩
    · rintro ⟨m, hm⟩
      refine ⟨(m : Real), ?_⟩
      rintro _ ⟨t, rfl⟩
      by_contra h
      have hp := (hr t).preimage_mem_nhdsWithin (Ioi_mem_nhds (lt_of_not_ge h))
      obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
      obtain ⟨r, htr, hvr⟩ := exists_Ico_subset_of_mem_nhds hV
        ⟨t + 1, by simp⟩
      obtain ⟨u, hu, hur⟩ := hSd.exists_mem_open isOpen_Ioo
        (by obtain ⟨v, hv, hv'⟩ := exists_between htr; exact ⟨v, hv, hv'⟩)
      have hfu : (m : Real) < f u := hsub ⟨hvr ⟨hur.1.le, hur.2⟩, hur.1.le⟩
      obtain ⟨i, hi⟩ := hd ⟨u, hu⟩
      exact (not_lt_of_ge (hm i)) (by simpa [hi] using hfu)
  have hE (A : Nat → Nat → Set Omega) (w : Omega)
      (g : Nat → Real)
      (hA : ∀ m n, w ∈ A m n ↔ ∀ i : Fin n, g i.val ≤ (m : Real)) :
      w ∈ E A ↔ ∃ m : Nat, ∀ i : Nat, g i ≤ (m : Real) := by
    simp only [E, mem_iUnion, mem_iInter, hA]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, fun i => hm (i+1) ⟨i, Nat.lt_succ_self i⟩⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, fun n i => hm i.val⟩
  have hC : {w | BddAbove (Set.range (fun t => X t w))} =ᵐ[P] E C := by
    filter_upwards [hX.2.2.2.2] with w hw
    apply propext
    exact (hDenseBound _ (fun t => (hw t).1)).trans
      (hE C w _ (fun m n => Iff.rfl)).symm
  have hU (s : NNReal) :
      {w | BddAbove (Set.range (fun t => X t w))} =ᵐ[P] E (U s) := by
    filter_upwards [hX.2.2.2.2] with w hw
    apply propext
    have hShift : ∀ t : NNReal,
        ContinuousWithinAt (fun t => X (s+t) w - X s w) (Ici t) t := by
      intro t
      exact ((hw (s+t)).1.comp
        (continuous_const.add continuous_id).continuousWithinAt
        (fun u hu => (show s+t ≤ s+u from add_le_add_right (show t ≤ u from hu) s))).sub continuousWithinAt_const
    change BddAbove (Set.range (fun t => X t w)) ↔ w ∈ E (U s)
    rw [hE (U s) w (fun i => X (s+(d i).val) w-X s w) (fun m n => Iff.rfl),
      ← hDenseBound (fun t => X (s+t) w-X s w) hShift]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b-X s w, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact sub_le_sub_right (hb ⟨s+t, rfl⟩) _
    · rintro ⟨b, hb⟩
      have hpre := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun t => X t w) (fun t => (hw t).1) (fun t => by
          rcases (hw t).2 with h | h
          · subst t
            exact ⟨X 0 w, by simp⟩
          · exact h) s
      obtain ⟨c, hc⟩ := hpre
      refine ⟨max c (b + X s w), ?_⟩
      rintro _ ⟨t, rfl⟩
      by_cases ht : t ≤ s
      · exact (hc ⟨⟨t, zero_le, ht⟩, rfl⟩).trans (le_max_left _ _)
      · have h := hb ⟨t-s, rfl⟩
        change X (s+(t-s)) w-X s w ≤ b at h
        rw [add_comm s, tsub_add_cancel_of_le (le_of_not_ge ht)] at h
        exact (sub_le_iff_le_add.mp h).trans (le_max_right _ _)
  have hAnti (A : Nat → Nat → Set Omega) (g : Nat → Omega → Real)
      (hA : ∀ m n w, w ∈ A m n ↔ ∀ i : Fin n, g i.val w ≤ (m : Real)) :
      ∀ m, Antitone (A m) := by
    intro m n k hnk w hw
    exact (hA m n w).mpr (fun j => (hA m k w).mp hw (Fin.castLE hnk j))
  have hAntiC : ∀ m, Antitone (C m) := hAnti C (fun i w => X (d i).val w) (fun _ _ _ => Iff.rfl)
  have hAntiU : ∀ s m, Antitone (U s m) :=
    fun s => hAnti (U s) (fun i w => X (s+(d i).val) w-X s w) (fun _ _ _ => Iff.rfl)
  have hMono (A : Nat → Nat → Set Omega) (g : Nat → Omega → Real)
      (hA : ∀ m n w, w ∈ A m n ↔ ∀ i : Fin n, g i.val w ≤ (m : Real)) :
      ∀ n, Monotone (fun m => A m n) := by
    intro n m k hmk w hw
    exact (hA k n w).mpr (fun i => ((hA m n w).mp hw i).trans (by exact_mod_cast hmk))
  have hMonoC : ∀ n, Monotone (fun m => C m n) := hMono C (fun i w => X (d i).val w) (fun _ _ _ => Iff.rfl)
  have hMonoU : ∀ s n, Monotone (fun m => U s m n) :=
    fun s => hMono (U s) (fun i w => X (s+(d i).val) w-X s w) (fun _ _ _ => Iff.rfl)
  have hCeq (m n : Nat) : C m n =
      ⋂ i : Fin n, {w : Omega | X (d i.val).val w ≤ (m : Real)} := by
    ext w
    simp [C]
  have hUeq (s : NNReal) (m n : Nat) : U s m n =
      ⋂ i : Fin n, {w : Omega | X (s+(d i.val).val) w-X s w ≤ (m : Real)} := by
    ext w
    simp [U]
  have hMeasC : ∀ m n, MeasurableSet (C m n) := by
    intro m n
    rw [hCeq]
    exact MeasurableSet.iInter (fun i : Fin n =>
      measurableSet_le (hX.1 (d i.val).val) measurable_const)
  have hMeasU : ∀ s m n, MeasurableSet (U s m n) := by
    intro s m n
    rw [hUeq]
    exact MeasurableSet.iInter (fun i : Fin n =>
      measurableSet_le ((hX.1 (s+(d i.val).val)).sub (hX.1 s)) measurable_const)
  have hExtend (B : Set Omega) (hB : MeasurableSet B)
      (A A' : Nat → Nat → Set Omega)
      (hA : ∀ m, Antitone (A m)) (hA' : ∀ m, Antitone (A' m))
      (hMA : ∀ n, Monotone (fun m => A m n))
      (hMA' : ∀ n, Monotone (fun m => A' m n))
      (hMeas : ∀ m n, MeasurableSet (A m n))
      (hMeas' : ∀ m n, MeasurableSet (A' m n))
      (hFin : ∀ m n, P (B ∩ A m n) = P B * P (A' m n)) :
      P (B ∩ E A) = P B * P (E A') := by
    have hi (m : Nat) : P (B ∩ ⋂ n, A m n) = P B * P (⋂ n, A' m n) := by
      have hh : Antitone (fun n => B ∩ A m n) := by
        intro n k h w hw
        exact ⟨hw.1, hA m h hw.2⟩
      rw [inter_iInter, hh.measure_iInter
        (fun n => (hB.inter (hMeas m n)).nullMeasurableSet)
        ⟨0, measure_ne_top P _⟩,
        (hA' m).measure_iInter (fun n => (hMeas' m n).nullMeasurableSet)
          ⟨0, measure_ne_top P _⟩, ENNReal.mul_iInf (fun h => (measure_ne_top P B h).elim)]
      exact iInf_congr (hFin m)
    have hmA : Monotone (fun m => ⋂ n, A m n) := by
      intro m k hmk
      exact iInter_mono (fun n => hMA n hmk)
    have hmA' : Monotone (fun m => ⋂ n, A' m n) := by
      intro m k hmk
      exact iInter_mono (fun n => hMA' n hmk)
    unfold E
    have hh : Monotone (fun m => B ∩ ⋂ n, A m n) := by
      intro m k h w hw
      exact ⟨hw.1, hmA h hw.2⟩
    rw [inter_iUnion, hh.measure_iUnion,
      hmA'.measure_iUnion, ENNReal.mul_iSup]
    exact iSup_congr hi
  have hInd (s : NNReal) (B : Set Omega) (hB : @MeasurableSet Omega (F s) B) :
      P (B ∩ E C) = P B * P (E C) := by
    have hfin : ∀ m n, P (B ∩ U s m n) = P B * P (C m n) := by
      intro m n
      exact hIndependentOfPast s n (fun i => (d i.val).val)
        (fun _ => Iic (m : Real)) B (fun _ => measurableSet_Iic) hB
    have h := hExtend B (hLocal.1.2 s B hB) (U s) C
      (hAntiU s) hAntiC (hMonoU s) hMonoC (hMeasU s) hMeasC hfin
    have he : E (U s) =ᵐ[P] E C := (hU s).symm.trans hC
    have hb : (B ∩ E (U s) : Set Omega) =ᵐ[P] (B ∩ E C : Set Omega) := by
      filter_upwards [he] with w hw
      change (w ∈ B ∧ w ∈ E (U s)) = (w ∈ B ∧ w ∈ E C)
      change (w ∈ E (U s)) = (w ∈ E C) at hw
      rw [hw]
    rwa [measure_congr hb] at h
  have hFin : ∀ m n, P (E C ∩ C m n) = P (E C) * P (C m n) := by
    intro m n
    let s := Finset.univ.sup (fun i : Fin n => (d i.val).val)
    have hB : @MeasurableSet Omega (F s) (C m n) := by
      rw [hCeq]
      apply MeasurableSet.iInter
      intro i
      have hi : (d i.val).val ≤ s := by
        dsimp [s]
        exact Finset.le_sup (f := fun j : Fin n => (d j.val).val) (Finset.mem_univ i)
      exact measurableSet_le ((hAdapted _).mono (hLocal.1.1 hi) le_rfl) measurable_const
    rw [inter_comm, mul_comm]
    exact hInd s (C m n) hB
  have hEE := hExtend (E C) (MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter (hMeasC m)) C C hAntiC hAntiC hMonoC hMonoC hMeasC hMeasC hFin
  rw [inter_self] at hEE
  rw [measure_congr hC]
  by_cases h0 : P (E C) = 0
  · exact Or.inl h0
  · right
    exact (ENNReal.mul_eq_left h0 (measure_ne_top P _)).mp hEE.symm

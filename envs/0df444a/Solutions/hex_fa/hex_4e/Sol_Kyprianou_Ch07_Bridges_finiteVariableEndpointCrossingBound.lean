-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.finiteVariableEndpointCrossingBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:52:50.140809+00:00
-- url     : https://prove2.me/submissions/052b0f71-5366-4872-a627-556b12e5ad68

import Theorems.hex_5e.hex_44.Thm_AvramDividend_Classical_avram_e0_natural_filtration_from_leanlevy_increment
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsLevyProcess X P)
    (hm : ∀ t, Measurable (X t))
    (a b : Real) (T : Finset NNReal) (v : NNReal → NNReal)
    (hv : ∀ t ∈ T, t ≤ v t)
    (hGood : ∀ t ∈ T, (1/2 : ENNReal) ≤ P {w | |X (v t) w - X t w| ≤ a}) :
    P {w | ∃ t ∈ T, b+a < X t w} * (1/2 : ENNReal) ≤
      P {w | ∃ t ∈ T, b < X (v t) w} := by
  classical
  let ms : ∀ t, StronglyMeasurable (X t) := fun t => (hm t).stronglyMeasurable
  let F := Filtration.natural X ms
  have hF := AvramDividend.Classical.avram_e0_natural_filtration_from_leanlevy_increment
    X ms hX.start_zero hX.indep_increments
  let A (t : NNReal) : Set Omega := {w | b+a < X t w ∧
    ∀ u ∈ T, u < t → X u w ≤ b+a}
  let B (t : NNReal) : Set Omega := {w | |X (v t) w - X t w| ≤ a}
  have hA (t : NNReal) : MeasurableSet[F t] (A t) := by
    have hAt : @Measurable Omega Real (F t) inferInstance (X t) :=
      hF.1.adapted t
    have hPast (u : T) :
        MeasurableSet[F t] (if u.1 < t then {w | X u.1 w ≤ b+a} else univ) := by
      split_ifs with h
      · exact measurableSet_le (((hF.1.adapted u.1).mono (F.mono h.le) le_rfl))
          measurable_const
      · exact MeasurableSet.univ
    have he : A t = {w | b+a < X t w} ∩
        ⋂ u : T, (if u.1 < t then {w | X u.1 w ≤ b+a} else univ) := by
      ext w
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨hw, hp⟩
        refine ⟨hw, fun u => ?_⟩
        split_ifs with h
        · exact hp u.1 u.2 h
        · exact mem_univ _
      · rintro ⟨hw, hp⟩
        refine ⟨hw, fun u hu hut => ?_⟩
        simpa [hut] using hp ⟨u, hu⟩
    rw [he]
    exact (measurableSet_lt measurable_const hAt).inter
      (MeasurableSet.iInter hPast)
  have hAm (t : NNReal) : MeasurableSet (A t) := F.le t _ (hA t)
  have hBm (t : NNReal) : MeasurableSet (B t) :=
    measurableSet_le ((hm (v t)).sub (hm t)).abs measurable_const
  have hDis : PairwiseDisjoint (↑T : Set NNReal) A := by
    intro s hs t ht hne
    apply Set.disjoint_left.2
    intro w hwS hwT
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_lt_of_ge (hwT.2 s hs h)) hwS.1
    · exact (not_lt_of_ge (hwS.2 t ht h)) hwT.1
  have hCover : {w | ∃ t ∈ T, b+a < X t w} = ⋃ t ∈ T, A t := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht, hwt⟩
      let S := T.filter (fun u => b+a < X u w)
      have hS : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht,hwt⟩⟩
      let u := S.min' hS
      have hu := Finset.mem_filter.mp (Finset.min'_mem S hS)
      refine ⟨u, hu.1, hu.2, fun v hv hvu => ?_⟩
      apply le_of_not_gt
      intro hvg
      exact (not_lt_of_ge (Finset.min'_le S v (Finset.mem_filter.mpr ⟨hv,hvg⟩))) hvu
    · rintro ⟨t, ht, hw⟩
      exact ⟨t, ht, hw.1⟩
  have hFactor (t : NNReal) (ht : t ∈ T) :
      P (A t ∩ B t) = P (A t) * P (B t) := by
    have hB : MeasurableSet[MeasurableSpace.comap
        (fun w => X (v t) w - X t w) inferInstance] (B t) :=
      ⟨{x : Real | |x| ≤ a}, measurableSet_le measurable_id.abs measurable_const, rfl⟩
    have he := ((hF.2 t (v t) (hv t ht)).indepSet_of_measurableSet hB (hA t)).measure_inter_eq_mul
    simpa [inter_comm, mul_comm] using he
  have hd' : PairwiseDisjoint (↑T : Set NNReal) (fun t => A t ∩ B t) := by
    intro s hs t ht hst
    exact (hDis hs ht hst).mono inter_subset_left inter_subset_left
  have hSub : (⋃ t ∈ T, A t ∩ B t) ⊆ {w | ∃ t ∈ T, b < X (v t) w} := by
    intro w hw
    obtain ⟨t, hw⟩ := mem_iUnion.1 hw
    obtain ⟨ht, hwA, hwB⟩ := mem_iUnion.1 hw
    have hwA' : b+a < X t w := hwA.1
    change |X (v t) w - X t w| ≤ a at hwB
    refine ⟨t,ht,?_⟩
    have h := neg_abs_le (X (v t) w-X t w)
    linarith
  rw [hCover, measure_biUnion_finset hDis (fun t _ => hAm t), Finset.sum_mul]
  calc
    (∑ t ∈ T, P (A t) * (1/2 : ENNReal)) ≤ ∑ t ∈ T, P (A t ∩ B t) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [hFactor t ht]
      gcongr
      exact hGood t ht
    _ = P (⋃ t ∈ T, A t ∩ B t) :=
      (measure_biUnion_finset hd' (fun t _ => (hAm t).inter (hBm t))).symm
    _ ≤ P {w | ∃ t ∈ T, b < X (v t) w} := measure_mono hSub

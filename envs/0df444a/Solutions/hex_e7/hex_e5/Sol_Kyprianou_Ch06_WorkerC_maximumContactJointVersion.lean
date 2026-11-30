-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.maximumContactJointVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:38:23.359131+00:00
-- url     : https://prove2.me/submissions/cb7dac1b-78a5-4021-8780-34da651cda65

import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_49.hex_bf.Thm_Kyprianou_Ch04_levyJointMeasurableVersionV1
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    ∃ C : Set (NNReal × Omega), MeasurableSet C ∧
      ∀ᵐ w ∂P, ∀ t : NNReal,
        ((t,w) ∈ C ↔ X t w = runningMaximum X t w) := by
  classical
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  obtain ⟨Z, hZ, hZY⟩ := Kyprianou.Ch04.levyJointMeasurableVersionV1 P Y
    (Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX)
  have hZE : ∀ᵐ w ∂P, ∀ t, Z t w = X t w := by
    filter_upwards [hZY, hX.2.1] with w hw hz
    intro t
    rw [hw t]
    by_cases ht : t = 0
    · simp [Y, ht, hz]
    · simp [Y, ht]
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let S := insert 0 D
  have hSc : S.Countable := hDc.insert 0
  have hSd : Dense S := hDd.mono (Set.subset_insert _ _)
  have hS0 : (0 : NNReal) ∈ S := Set.mem_insert _ _
  letI : Countable S := hSc.to_subtype
  letI : Nonempty S := ⟨⟨0, hS0⟩⟩
  let g : S → NNReal × Omega → Real := fun u z => if u.1 ≤ z.1 then X u.1 z.2 else X 0 z.2
  have hg : ∀ u, Measurable (g u) := fun u =>
    Measurable.ite (measurableSet_le measurable_const measurable_fst)
      ((hX.1 _).comp measurable_snd) ((hX.1 0).comp measurable_snd)
  let C : Set (NNReal × Omega) := {z | Z z.1 z.2 = max (⨆ u : S, g u z) (Z z.1 z.2)}
  refine ⟨C, measurableSet_eq_fun hZ ((Measurable.iSup hg).max hZ), ?_⟩
  filter_upwards [hX.2.2.2.2, hZE] with w hw hwZ
  intro t
  have hSup : max (⨆ u : S, g u (t,w)) (Z t w) = runningMaximum X t w := by
    have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun t => X t w) (fun t => (hw t).1) (fun t => by
        rcases (hw t).2 with h | h
        · subst t
          exact ⟨X 0 w, by simp⟩
        · exact h) t
    have hB : BddAbove (Set.range fun u : S => g u (t,w)) := by
      obtain ⟨b, hb⟩ := hb
      refine ⟨b, ?_⟩
      rintro _ ⟨u, rfl⟩
      change (if u.1 ≤ t then X u.1 w else X 0 w) ≤ b
      split
      · rename_i h
        exact hb ⟨⟨u.1, ⟨zero_le, h⟩⟩, rfl⟩
      · exact hb ⟨⟨0, ⟨le_rfl, zero_le⟩⟩, rfl⟩
    have hB' : BddAbove (Set.range fun u : {u : NNReal // u ∈ S ∧ u ≤ t} =>
        X u.1 w) := by
      obtain ⟨b, hb⟩ := hb
      refine ⟨b, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact hb ⟨⟨u.1, ⟨zero_le, u.2.2⟩⟩, rfl⟩
    letI : Nonempty {u : NNReal // u ∈ S ∧ u ≤ t} := ⟨⟨0, hS0, zero_le⟩⟩
    have hEq : (⨆ u : S, g u (t,w)) =
        ⨆ u : {u : NNReal // u ∈ S ∧ u ≤ t}, X u.1 w := by
      apply le_antisymm
      · apply ciSup_le
        intro u
        change (if u.1 ≤ t then X u.1 w else X 0 w) ≤ _
        split
        · rename_i h
          exact le_ciSup hB' ⟨u.1, u.2, h⟩
        · exact le_ciSup hB' ⟨0, hS0, zero_le⟩
      · apply ciSup_le
        intro u
        have h := le_ciSup hB (⟨u.1, u.2.1⟩ : S)
        simpa [g, u.2.2] using h
    rw [hEq, hwZ t]
    unfold runningMaximum
    rw [Set.image_eq_range]
    exact (AvramDividend.Classical.dense_timeSup_with_endpoint
      (fun t => X t w) (fun t => (hw t).1) S hSd hS0 t hb).symm
  change Z t w = max (⨆ u : S, g u (t,w)) (Z t w) ↔ _
  rw [hSup, hwZ t]

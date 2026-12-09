-- Prove2me | solution 1 for Noba2021.Bridges.restartDrawdownStoppingTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:23:06.109292+00:00
-- url     : https://prove2.me/submissions/ed24d90b-b71d-4d77-a8b8-4ddbd6d73c8d

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_ca.Thm_Noba2021_Bridges_adaptedPostStopDriver
import Theorems.hex_01.hex_03.Thm_Noba2021_Bridges_adaptedRunningSupFromCadlag
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_22.hex_a9.Thm_Noba2021_Bridges_restartDrawdownClock
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (X : ℝ≥0 → Ω → ℝ) (hA : Adapted F X) (hC : ∀ ω, IsCadlag (fun t => X t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (a : ℝ) (ha : 0 ≤ a) :
    ∃ T : Ω → WithTop ℝ≥0, IsStoppingTime F T ∧ (∀ ω, τ ω = ⊤ → T ω = ⊤) ∧
      ∀ ω (s : ℝ≥0), τ ω = (s:WithTop ℝ≥0) →
        let Y (u : ℝ≥0) := X (s+u) ω-X s ω
        let R : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup Y t-Y t) a ()
        (T ω:ℝ≥0∞) = (s:ℝ≥0∞)+R := by
  let Z (t : ℝ≥0) (ω : Ω) := X t ω-X ((min (t:WithTop ℝ≥0) (τ ω)).untopD 0) ω
  let D (t : ℝ≥0) (ω : Ω) := LevyExtrema.SBA.runSup (fun u => Z u ω) t-Z t ω
  obtain ⟨hZA,hZC,hB,hF⟩ := Noba2021.Bridges.adaptedPostStopDriver F X hA hC τ hτ
  have hS := Noba2021.Bridges.adaptedRunningSupFromCadlag F Z hZA
    (fun ω => (hZC ω).2) (fun ω => (hZC ω).1)
  have hD : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => D s ω) (Ici t) t := by
    refine Eventually.of_forall (fun ω t => ?_)
    exact (((Noba2021.Bridges.runningSupForCadlag (fun u => Z u ω)
      (hZC ω).2 (hZC ω).1).2.2 t).sub ((hZC ω).2 t).1)
  have hDA : Adapted F D := fun t => (hS t).sub (hZA t)
  let T := firstAbove D a
  refine ⟨T,Noba2021.Bridges.adaptedStrictPassageStopping M D a hDA hD,?_,?_⟩
  · intro ω ht
    have hz (t : ℝ≥0) : Z t ω = 0 := hB ω t (ht.symm ▸ le_top)
    have hzero (t : ℝ≥0) : D t ω = 0 := by
      have he : (fun t => Z t ω) = fun _ : ℝ≥0 => (0:ℝ) := funext hz
      have hi : ((fun _ : ℝ≥0 => (0:ℝ)) '' Icc 0 t) = {0} := by
        ext u
        exact ⟨fun ⟨_,_,h⟩ => mem_singleton_iff.mpr h.symm,
          fun h => ⟨0,⟨bot_le,bot_le⟩,(mem_singleton_iff.mp h).symm⟩⟩
      change sSup ((fun t => Z t ω) '' Icc 0 t)-Z t ω = 0
      rw [he,hi,csSup_singleton,hz,sub_self]
    have hn : {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ a < D t ω ∧ u = (t:WithTop ℝ≥0)} = ∅ := by
      ext u
      simp [hzero,not_lt.mpr ha]
    unfold T firstAbove
    rw [hn,sInf_empty]
  · intro ω s hs
    let Y (u : ℝ≥0) := X (s+u) ω-X s ω
    have hb (t : ℝ≥0) (ht : t ≤ s) : Z t ω = 0 :=
      hB ω t (hs.symm ▸ WithTop.coe_le_coe.mpr ht)
    have hf (u : ℝ≥0) : Z (s+u) ω = Y u := hF ω s hs u
    have He : T ω = firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup (fun u => Z u ω) t-Z t ω) a () :=
      rfl
    have H := Noba2021.Bridges.restartDrawdownClock (fun t => Z t ω) Y s a ha (hZC ω).2 hb hf
    exact He.trans H

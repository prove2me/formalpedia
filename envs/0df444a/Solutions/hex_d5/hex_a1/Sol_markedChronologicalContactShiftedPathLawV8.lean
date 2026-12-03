-- Prove2me | solution 1 for markedChronologicalContactShiftedPathLawV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:39:31.233804+00:00
-- url     : https://prove2.me/submissions/1b2a0e54-85c9-4962-bbc6-07aafeff942e

import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (F t) A)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C (w : Ω) : Set NNReal := {r | X r w = runningMaximum X r w}
    let T (n : Nat) (w : Ω) : WithTop NNReal :=
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    ∀ (n : Nat) (A : Set (NNReal → ℝ)), MeasurableSet A →
      P {w | T n w ≠ ⊤ ∧ (fun t => X ((T n w).untopD 0+t) w-X ((T n w).untopD 0) w) ∈ A} =
      P {w | T n w ≠ ⊤} * P {w | (fun t => X t w) ∈ A} := by
  dsimp only
  let C (w : Ω) : Set NNReal := {r | X r w = runningMaximum X r w}
  let T (n : Nat) (w : Ω) : WithTop NNReal :=
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
  have hStop : ∀ n, IsStopTime F (T n) :=
    (Kyprianou.Ch06.WorkerC.markedContactIndexRegeneration P F X L hX hL hComplete hMarked).1
  obtain ⟨_,_,M,_,_,_,_,hCount⟩ := hMarked
  have hClock : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite := by
    filter_upwards [hCount] with w hw
    intro t
    have hs : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} =
        C w ∩ Ioc 0 t := by
      ext u; simp [C,and_assoc,and_left_comm,and_comm]
    exact hs ▸ (hw t).1
  intro n A hA
  have hGood : ∀ᵐ w ∂P, T n w ≠ ⊤ →
      X ((T n w).untopD 0) w = runningMaximum X ((T n w).untopD 0) w := by
    filter_upwards [hClock] with w hw hf
    by_cases hn : n = 0
    · subst n
      have hz : T 0 w = 0 := le_antisymm (sInf_le ⟨0,Nat.zero_le _,rfl⟩) bot_le
      rw [hz]
      simp [runningMaximum]
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      have hm := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained (C w) hw n
        (Nat.pos_of_ne_zero hn) u hu.symm
      rw [← hu,WithTop.untopD_coe]
      exact hm.2.1
  have hBad : P {w | T n w ≠ ⊤ ∧
      X ((T n w).untopD 0) w ≠ runningMaximum X ((T n w).untopD 0) w} = 0 := by
    apply measure_mono_null _ (ae_iff.mp hGood)
    intro w hw hh
    exact hw.2 (hh hw.1)
  let proj (g : NNReal → ℝ × ℝ × NNReal) (t : NNReal) := (g t).1
  have hp : Measurable proj := measurable_pi_lambda _
    (fun t => measurable_fst.comp (measurable_pi_apply t))
  have hu : @MeasurableSet Ω (InformationAtStop F (T n)) Set.univ := MeasurableSet.univ
  have hh := hL.2.2.2.2.2.1 (T n) (hStop n) hBad Set.univ hu (proj ⁻¹' A) (hp hA)
  change P {w | T n w ≠ ⊤ ∧ _} = P {w | T n w ≠ ⊤} * _
  have hLeft : P {w | T n w ≠ ⊤ ∧ w ∈ Set.univ ∧ ShiftedLocalTimeTriple X L (T n) w ∈ proj ⁻¹' A} =
      P {w | T n w ≠ ⊤ ∧ (fun t => X ((T n w).untopD 0+t) w-X ((T n w).untopD 0) w) ∈ A} := by
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_univ,true_and,Set.mem_preimage]
    constructor <;> rintro ⟨hf,ha⟩ <;> refine ⟨hf,?_⟩ <;>
      simpa [proj,ShiftedLocalTimeTriple,hf] using ha
  have hRight : P {w | OriginalLocalTimeTriple X L w ∈ proj ⁻¹' A} =
      P {w | (fun t => X t w) ∈ A} := rfl
  rw [hLeft,hRight] at hh
  simpa only [Set.mem_univ,and_true] using hh


-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:26:43.497763+00:00
-- url     : https://prove2.me/submissions/48868595-5f26-49af-9c9e-c69d861e12df

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_3b.hex_ab.Thm_Kyprianou_Ch06_Bridges_shiftSubSingleMeasurableV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    Measurable (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ∧
      Measurable (fun a : NNReal × ExcursionMarkV2 => excursionLifetimeV2 a.2) := by
  have hShift : Measurable (fun x : NNReal => x - s) := by
    exact Kyprianou.Ch06.Bridges.shiftSubSingleMeasurableV2 s
  have hFstProj : Measurable (fun a : NNReal × ExcursionMarkV2 => a.1) := by
    exact measurable_fst
  have hSndProj : Measurable (fun a : NNReal × ExcursionMarkV2 => a.2) := by
    exact measurable_snd
  have hFirstComp : Measurable (fun a : NNReal × ExcursionMarkV2 => a.1 - s) := by
    have heq : (fun a : NNReal × ExcursionMarkV2 => a.1 - s) =
        (fun x : NNReal => x - s) ∘ (fun a : NNReal × ExcursionMarkV2 => a.1) := by
      rfl
    have hcirc : Measurable ((fun x : NNReal => x - s) ∘
        (fun a : NNReal × ExcursionMarkV2 => a.1)) := by
      exact hShift.comp hFstProj
    rw [heq]
    exact hcirc
  have hPair : Measurable (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) := by
    exact hFirstComp.prodMk hSndProj
  have hProjMeas : Measurable excursionLifetimeV2 ∧
      Measurable excursionDepthV2 ∧ Measurable excursionTerminalHeightV2 := by
    exact Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hLife : Measurable excursionLifetimeV2 := by
    obtain ⟨hl, _, _⟩ := hProjMeas
    exact hl
  have hLifeComp : Measurable (fun a : NNReal × ExcursionMarkV2 =>
      excursionLifetimeV2 a.2) := by
    have hcomp2 : (fun a : NNReal × ExcursionMarkV2 => excursionLifetimeV2 a.2) =
        excursionLifetimeV2 ∘ (fun a : NNReal × ExcursionMarkV2 => a.2) := by
      rfl
    have hcirc2 : Measurable (excursionLifetimeV2 ∘
        (fun a : NNReal × ExcursionMarkV2 => a.2)) := by
      exact hLife.comp hSndProj
    rw [hcomp2]
    exact hcirc2
  exact ⟨hPair, hLifeComp⟩

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.residualLifetimeThreeLevelSurvivalIterateV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:06:13.249164+00:00
-- url     : https://prove2.me/submissions/10e6eea7-6dae-4917-8852-429813fb5a85

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_9d.hex_82.Thm_Kyprianou_Ch06_Bridges_tailResidualMonoV2
import Theorems.hex_69.hex_67.Thm_Kyprianou_Ch06_Bridges_residualLifetimeTelescopingV2
import Theorems.hex_31.hex_6a.Thm_Kyprianou_Ch06_Bridges_residualLifetimeTwoLevelSurvivalIterateV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (life : WithTop NNReal) (s t u : NNReal) (h : life ≠ ⊤)
    (hstu : ((s + (t + u) : NNReal) : WithTop NNReal) < life) :
    (((s + t : NNReal) : WithTop NNReal) < life) ∧
      ((s : WithTop NNReal) < life) ∧
      (((life.untopD 0 - (s + (t + u)) : NNReal) : WithTop NNReal) ≤
        ((life.untopD 0 - s : NNReal) : WithTop NNReal)) := by
  have hAssoc : s + (t + u) = (s + t) + u := by
    exact (add_assoc s t u).symm
  have hstu2 : (((s + t) + u : NNReal) : WithTop NNReal) < life := by
    have heq : ((s + (t + u) : NNReal) : WithTop NNReal) =
        (((s + t) + u : NNReal) : WithTop NNReal) := by
      rw [hAssoc]
    rw [← heq]
    exact hstu
  have hTwo1 := Kyprianou.Ch06.Bridges.residualLifetimeTwoLevelSurvivalIterateV2
    life (s + t) u h hstu2
  have hSurvST : (((s + t : NNReal)) : WithTop NNReal) < life := by
    obtain ⟨hs, _, _⟩ := hTwo1
    exact hs
  have hTwo2app := Kyprianou.Ch06.Bridges.residualLifetimeTwoLevelSurvivalIterateV2
    life s t h hSurvST
  have hSurvS : (s : WithTop NNReal) < life := by
    obtain ⟨hs, _, _⟩ := hTwo2app
    exact hs
  have hMono2 : ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) ≤
      ((life.untopD 0 - s : NNReal) : WithTop NNReal) := by
    obtain ⟨_, hm, _⟩ := hTwo2app
    exact hm
  have hMonoTrans : ((life.untopD 0 - (s + (t + u)) : NNReal) : WithTop NNReal) ≤
      ((life.untopD 0 - s : NNReal) : WithTop NNReal) := by
    have heq3 : ((life.untopD 0 - (s + (t + u)) : NNReal) : WithTop NNReal) =
        ((life.untopD 0 - ((s + t) + u) : NNReal) : WithTop NNReal) := by
      rw [hAssoc]
    rw [heq3]
    obtain ⟨_, hm, _⟩ := hTwo1
    exact le_trans hm hMono2
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  have hShiftMeas : Measurable (fun a : NNReal × ExcursionMarkV2 =>
      (a.1 - s, a.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hLifeMeas : Measurable excursionLifetimeV2 := by
    obtain ⟨hl, _, _⟩ := hProj
    exact hl
  exact ⟨hSurvST, hSurvS, hMonoTrans⟩

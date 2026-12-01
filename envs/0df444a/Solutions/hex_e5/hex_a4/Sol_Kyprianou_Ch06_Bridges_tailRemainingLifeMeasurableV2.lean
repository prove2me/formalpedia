-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRemainingLifeMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:03:08.109152+00:00
-- url     : https://prove2.me/submissions/31f6efce-7286-441f-a5a3-3f2d82e7e682

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (s : NNReal) :
    Measurable (fun l : WithTop NNReal =>
      (if l = ⊤ then ⊤ else (((l.untopD 0 - s : NNReal)) : WithTop NNReal))) := by
  have hSet : MeasurableSet ({⊤} : Set (WithTop NNReal)) :=
    MeasurableSet.singleton ⊤
  have hConst : Measurable (fun _ : WithTop NNReal => (⊤ : WithTop NNReal)) :=
    measurable_const
  have hUntop : Measurable (fun l : WithTop NNReal => l.untopD 0) :=
    WithTop.measurable_untopD 0
  have hSub : Measurable (fun a : NNReal => a - s) := by
    measurability
  have hCoe : Measurable (fun a : NNReal => (a : WithTop NNReal)) := by
    measurability
  have hG : Measurable
      (fun l : WithTop NNReal => ((l.untopD 0 - s : NNReal) : WithTop NNReal)) :=
    hCoe.comp (hSub.comp hUntop)
  have hPW : Measurable
      (Set.piecewise ({⊤} : Set (WithTop NNReal))
        (fun _ => (⊤ : WithTop NNReal))
        (fun l => ((l.untopD 0 - s : NNReal) : WithTop NNReal))) :=
    Measurable.piecewise hSet hConst hG
  have hEq : (fun l : WithTop NNReal =>
      (if l = ⊤ then ⊤ else ((l.untopD 0 - s : NNReal) : WithTop NNReal))) =
      Set.piecewise ({⊤} : Set (WithTop NNReal))
        (fun _ => (⊤ : WithTop NNReal))
        (fun l => ((l.untopD 0 - s : NNReal) : WithTop NNReal)) := by
    funext l
    by_cases h : l = ⊤
    · simp [h]
    · simp [h]
  rw [hEq]
  exact hPW

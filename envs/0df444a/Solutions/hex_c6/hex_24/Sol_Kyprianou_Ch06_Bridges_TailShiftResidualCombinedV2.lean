-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailShiftResidualCombinedV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T16:38:38.82974+00:00
-- url     : https://prove2.me/submissions/3b7a9dc5-f3d5-45ee-ae55-1faebf485a75

import Mathlib
import Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
import Theorems.hex_10.hex_b4.Thm_Kyprianou_Ch06_Bridges_TailShiftImagePosV2
import Theorems.hex_2c.hex_91.Thm_Kyprianou_Ch06_Bridges_SurvivalToLeUntopV2
import Theorems.hex_72.hex_2f.Thm_Kyprianou_Ch06_Bridges_ResidualLifeRestoreV2
set_option autoImplicit false
open Set MeasureTheory

theorem solution (E : Type) [MeasurableSpace E] (s : NNReal) (l : WithTop NNReal)
    (h : (s : WithTop NNReal) < l) (hne : l ≠ ⊤) :
    Measurable (fun a : NNReal × E => (a.1 - s, a.2)) ∧
    ((fun a : NNReal × E => (a.1 - s, a.2)) '' {a : NNReal × E | s < a.1} ⊆ {b : NNReal × E | 0 < b.1}) ∧
    (s ≤ l.untopD 0) ∧
    ((((l.untopD 0 - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = l) ∧
      ((l.untopD 0 - s : NNReal) ≤ l.untopD 0 ∧ 0 ≤ l.untopD 0 - s)) := by
  have hmeas_full := Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 E s
  have hmeas : Measurable (fun a : NNReal × E => (a.1 - s, a.2)) := hmeas_full.1
  have himg_full := Kyprianou.Ch06.Bridges.TailShiftImagePosV2 E s
  have himg : (fun a : NNReal × E => (a.1 - s, a.2)) '' {a : NNReal × E | s < a.1} ⊆
      {b : NNReal × E | 0 < b.1} := himg_full.2.2.1
  have hsurv_full := Kyprianou.Ch06.Bridges.SurvivalToLeUntopV2 l s h hne
  have hle_untop : s ≤ l.untopD 0 := hsurv_full.1
  have hres_eq : ((l.untopD 0 - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = l :=
    hsurv_full.2.1
  have hbnd : (l.untopD 0 - s : NNReal) ≤ l.untopD 0 ∧ 0 ≤ l.untopD 0 - s :=
    hsurv_full.2.2.1
  exact ⟨hmeas, himg, hle_untop, hres_eq, hbnd⟩

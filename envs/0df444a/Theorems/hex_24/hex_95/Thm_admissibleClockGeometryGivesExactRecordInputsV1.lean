-- Prove2me | Theorems.hex_24.hex_95.Thm_admissibleClockGeometryGivesExactRecordInputsV1
-- name    : admissibleClockGeometryGivesExactRecordInputsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:26:11.480794+00:00
-- url     : https://prove2.me/theorems/2495c66d-5dc6-59e5-9d98-fa685d62a6a6
-- title:
--   An admissible clock supplies the exact positive own-label chronological record inputs
-- statement:
--   Under the actual record-growth and precontact geometry the strict chronological record is encoded at its positive own clock label, with the exact inverse left and preceding maximum values.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_8a.hex_93.Thm_actualLadderLeftCoordinatesAtNewChronologicalRecordV1
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Set Filter Kyprianou.Ch06
open scoped NNReal
open scoped NNReal Topology

theorem admissibleClockGeometryGivesExactRecordInputsV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (h0 : inverseLocalTime L 0 w = (0:WithTop NNReal))
    (hX0 : X 0 w = 0)
    (hR : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun u => L u w))
    (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hAfter : ∀ (t : NNReal), 0 < t → ∀ x : ℝ,
      (∀ r < t, runningMaximum X r w ≤ x) → x < X t w →
      ∀ u > t, sSup ((fun a => L a w) '' Iio t) < L u w)
    (hLast : ∀ (t : NNReal), 0 < t →
      let g := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
      let s := sSup ((fun a => L a w) '' Iio t)
      g < t → 0 < g →
        (∃ r < s, inverseLocalTime L r w = (g:WithTop NNReal)) ∨
        (∀ b : ℝ, b < runningMaximum X g w →
          ∃ a < g, b < runningMaximum X a w)) :
    let M (t : NNReal) := runningMaximum X t w
    let G (t : NNReal) := sSup {u : NNReal | u < t ∧ X u w = M u}
    let τ (s : NNReal) := inverseLocalTime L s w
    let H (s : NNReal) := M ((τ s).untopD 0)
    let HL (s : NNReal) := sSup {z : ℝ | ∃ r < s, z = H r}
    let P (t : NNReal) := sSup {z : ℝ | ∃ r < t, z = X r w}
    (∀ (x : ℝ) (t : NNReal), 0 < t → (∀ r < t, M r ≤ x) → x < X t w →
      ∃ s : NNReal, 0 < s ∧ τ s = (t:WithTop NNReal) ∧
        (∀ r < s, τ r < (t:WithTop NNReal))) ∧
    (∀ (s t : NNReal), 0 < s → 0 < t → τ s = (t:WithTop NNReal) →
      (∀ r < s, τ r < (t:WithTop NNReal)) →
      inverseLocalTimeLeft L s w = (G t:WithTop NNReal) ∧ HL s = P t) := by sorry

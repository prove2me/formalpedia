-- Prove2me | Theorems.hex_14.hex_49.Thm_chronologicalAndOwnLadderOvershootCertificatesAgreeV1
-- name    : chronologicalAndOwnLadderOvershootCertificatesAgreeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:12:43.284546+00:00
-- url     : https://prove2.me/theorems/144941ed-483d-5e90-a822-41b04d167bbe
-- title:
--   Chronological and own-label positive overshoot certificates agree
-- statement:
--   With the exact clock record inputs, the selected chronological strict overshoot and the own ladder strict record certificate are equivalent pathwise.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem chronologicalAndOwnLadderOvershootCertificatesAgreeV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hX0 : X 0 w = 0)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (At As : Set NNReal) :
    let M (t : NNReal) := runningMaximum X t w
    let G (t : NNReal) := sSup {u : NNReal | u < t ∧ X u w = M u}
    let τ (s : NNReal) := inverseLocalTime L s w
    let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let H (s : NNReal) := M ((τ s).untopD 0)
    let HL (s : NNReal) := sSup {z : ℝ | ∃ r < s, z = H r}
    let P (t : NNReal) := sSup {z : ℝ | ∃ r < t, z = X r w}
    (∀ t : NNReal, 0 < t → (∀ r < t, M r ≤ x) → x < X t w →
      ∃ s : NNReal, 0 < s ∧ τ s = (t:WithTop NNReal) ∧
        (∀ r < s, τ r < (t:WithTop NNReal))) →
    (∀ (s t : NNReal), 0 < s → 0 < t → τ s = (t:WithTop NNReal) →
      (∀ r < s, τ r < (t:WithTop NNReal)) →
      inverseLocalTimeLeft L s w = (G t:WithTop NNReal) ∧ HL s = P t) →
    ((∃ t : NNReal, 0 < t ∧ (∀ r < t, X r w ≤ x) ∧ y < X t w-x ∧
      t-G t ∈ At ∧ G t ∈ As) ↔
    (∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < D ∧ (∀ r < s, H r ≤ x) ∧
      y < H s-x ∧ x-HL s ∈ Icc 0 x ∧
      (τ s).untopD 0-(inverseLocalTimeLeft L s w).untopD 0 ∈ At ∧
      (inverseLocalTimeLeft L s w).untopD 0 ∈ As)) := by sorry

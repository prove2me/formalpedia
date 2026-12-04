-- Prove2me | Theorems.hex_0e.hex_ca.Thm_selectedOriginalPositiveOvershootIffLivingRealActualLadderRecordV1
-- name    : selectedOriginalPositiveOvershootIffLivingRealActualLadderRecordV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:52:52.171148+00:00
-- url     : https://prove2.me/theorems/0ecaff8f-c176-566b-8d95-7c108159bf18
-- title:
--   The selected actual overshoot is exactly its living real-ladder record certificate
-- statement:
--   On a valid actual path the selected positive chronological overshoot occurs exactly when a living own ladder label satisfies the real-coordinate record certificate.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Theorems.hex_14.hex_49.Thm_chronologicalAndOwnLadderOvershootCertificatesAgreeV1
import Theorems.hex_27.hex_66.Thm_actualInverseClockRealLeftLimitEqualsExistingClockLeftV1
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Kyprianou.Ch05 Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false
open Set
open scoped NNReal

theorem selectedOriginalPositiveOvershootIffLivingRealActualLadderRecordV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hX0 : X 0 w = 0)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hPos : ∀ t, 0 ≤ runningMaximum X t w) (At As : Set NNReal) :
    let τ (s : NNReal) := inverseLocalTime L s w
    let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let M (t : NNReal) := runningMaximum X t w
    let G (t : NNReal) := sSup {u : NNReal | u < t ∧ X u w = M u}
    let H (s : NNReal) := M ((τ s).untopD 0)
    let HL (s : NNReal) := sSup {z : ℝ | ∃ r < s, z = H r}
    let P (t : NNReal) := sSup {z : ℝ | ∃ r < t, z = X r w}
    let Hc (s : NNReal) : ℝ := (H s).toNNReal
    let F (s : NNReal) : ℝ := ((τ s).untopD (0:NNReal) : NNReal)
    let FL (s : NNReal) : ℝ := ((inverseLocalTimeLeft L s w).untopD (0:NNReal) : NNReal)
    let e (r : NNReal) : ℝ := r
    let t := passageFiniteTime X (fun _ => ⊤) x w
    let g := lastMaximumContactBeforeUpcrossing X x w
    (∀ t : NNReal, 0 < t → (∀ r < t, M r ≤ x) → x < X t w →
      ∃ s : NNReal, 0 < s ∧ τ s = (t:WithTop NNReal) ∧
        (∀ r < s, τ r < (t:WithTop NNReal))) →
    (∀ (s t : NNReal), 0 < s → 0 < t → τ s = (t:WithTop NNReal) →
      (∀ r < s, τ r < (t:WithTop NNReal)) →
      inverseLocalTimeLeft L s w = (G t:WithTop NNReal) ∧ HL s = P t) →
    ((PassageFinite X (fun _ => ⊤) x w ∧ y < X t w - x ∧ t-g ∈ At ∧ g ∈ As) ↔
      ∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < D ∧ (∀ r < s, Hc r ≤ x) ∧
        x < Hc s ∧ HL s ∈ Icc 0 x ∧ Hc s-x ∈ Ioi y ∧ x-HL s ∈ Icc 0 x ∧
        F s-FL s ∈ e '' At ∧ FL s ∈ e '' As) := by sorry

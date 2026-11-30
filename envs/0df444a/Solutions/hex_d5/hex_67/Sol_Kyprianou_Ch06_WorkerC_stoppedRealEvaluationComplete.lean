-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.stoppedRealEvaluationComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:02:39.433142+00:00
-- url     : https://prove2.me/submissions/1dfdb7dd-b62e-4190-a33b-e3126f981eb4

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_37.hex_ff.Thm_EthierKurtz_K2aux_stopped_adapted
import Mathlib.Probability.Process.Stopping
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F)
    (hComplete : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (X : NNReal → Omega → Real)
    (hAdapt : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (T : Omega → WithTop NNReal) (hT : IsStopTime F T) :
    @Measurable Omega Real (InformationAtStop F T) inferInstance
      (fun w => X ((T w).untopD 0) w) := by
  classical
  let G : Filtration NNReal (inferInstance : MeasurableSpace Omega) := ⟨F,hF.1,hF.2⟩
  have hTG : IsStoppingTime G T := hT
  let N : Set Omega := {w | ¬ ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t}
  have hNull : P N = 0 := ae_iff.mp hRC
  let Y : NNReal → Omega → Real := fun t w => if w ∈ N then 0 else X t w
  have hY (t : NNReal) : Measurable[G t] (Y t) :=
    Measurable.ite (hComplete t N hNull) measurable_const (hAdapt t)
  have hYr (w : Omega) (t : NNReal) :
      ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    by_cases hw : w ∈ N
    · simpa [Y,hw] using (continuousWithinAt_const (b := (0 : Real)))
    · have hgood : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t := by
        simpa [N] using hw
      simpa [Y,hw] using hgood t
  intro B hB
  apply MeasurableSpace.measurableSet_generateFrom
  intro t
  let D : Set Omega := {w | T w ≤ (t : WithTop NNReal)}
  let C : Set Omega := (stoppedProcess Y T t) ⁻¹' B ∩ D
  have hC : @MeasurableSet Omega (F t) C :=
    (EthierKurtz.K2aux.stopped_adapted hY hYr hTG t hB).inter (hT t)
  let A := (fun w => X ((T w).untopD 0) w) ⁻¹' B ∩ D
  have he : A \ N = C \ N := by
    ext w
    by_cases hw : w ∈ N
    · simp [A,C,hw]
    · by_cases ht : T w ≤ (t : WithTop NNReal)
      · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp
          (ne_of_lt (lt_of_le_of_lt ht (WithTop.coe_lt_top t)))
        have ht' : T w ≤ (t : WithTop NNReal) := ht
        have hs : stoppedProcess Y T t w = X ((T w).untopD 0) w := by
          rw [stoppedProcess_eq_of_ge ht']
          rw [← hu]
          change (if w ∈ N then 0 else X u w) = X u w
          simp [hw]
        simp [A,C,D,hw,ht,hs]
      · change (X ((T w).untopD 0) w ∈ B ∧ T w ≤ (t : WithTop NNReal)) ∧ w ∉ N ↔
          (stoppedProcess Y T t w ∈ B ∧ T w ≤ (t : WithTop NNReal)) ∧ w ∉ N
        exact ⟨fun h => (ht h.1.2).elim,fun h => (ht h.1.2).elim⟩
  have hAN : P (A ∩ N) = 0 := measure_mono_null inter_subset_right hNull
  have ha : A = (A \ N) ∪ (A ∩ N) := by
    ext w
    simp
    <;> tauto
  change @MeasurableSet Omega (F t) A
  rw [ha,he]
  exact (hC.diff (hComplete t N hNull)).union (hComplete t (A ∩ N) hAN)

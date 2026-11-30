-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.zeroLevyClockInfiniteLifetime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:36:47.432984+00:00
-- url     : https://prove2.me/submissions/25234294-03f5-4caa-9672-7a02f07a1851

import Theorems.hex_ee.hex_d9.Thm_Kyprianou_Ch06_WorkerC_divergentContactStopsForceClockUnbounded
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    (∀ᵐ w ∂P, ∀ t : NNReal, X t w = 0) →
      (∀ᵐ w ∂P, ∀ t : NNReal, inverseLocalTime L t w ≠ ⊤) ∧
      (∀ᵐ w ∂P, sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ) = ⊤) := by
  intro hz
  let T : Nat → Omega → WithTop NNReal := fun n _ => ((n : NNReal) : WithTop NNReal)
  have ht : ∀ n, IsStopTime F (T n) := by
    intro n t
    change @MeasurableSet Omega (F t) {w | ((n : NNReal) : WithTop NNReal) ≤ (t : WithTop NNReal)}
    by_cases h : (n : NNReal) ≤ t
    · simp [h]
    · simp [h]
  have hc : ∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ ∧
      X ((T n w).untopD 0) w = runningMaximum X ((T n w).untopD 0) w := by
    filter_upwards [hz] with w hw
    intro n
    have hm (t : NNReal) : runningMaximum X t w = 0 := by
      unfold runningMaximum
      have he : (fun u => X u w) '' Set.Icc (0 : NNReal) t = {0} := by
        ext x
        constructor
        · rintro ⟨u,_,rfl⟩
          simp [hw u]
        · intro hx
          have hx' : x = 0 := by simpa using hx
          subst x
          exact ⟨0,⟨le_rfl,zero_le⟩,hw 0⟩
      rw [he,csSup_singleton]
    exact ⟨WithTop.coe_ne_top,by rw [hm,hw]⟩
  have hd : ∀ᵐ w ∂P, ∀ r : NNReal, ∃ n : Nat, ∀ m : Nat, n ≤ m →
      r ≤ (T m w).untopD 0 := by
    apply Eventually.of_forall
    intro w r
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine ⟨n,fun m hm => ?_⟩
    change r ≤ ((m : NNReal) : WithTop NNReal).untopD 0
    rw [WithTop.untopD_coe]
    exact hn.le.trans (by exact_mod_cast hm)
  have hf := Kyprianou.Ch06.WorkerC.divergentContactStopsForceClockUnbounded
    P F X L hX hLocal hComplete hAdapted hIndependentOfPast T ht hc hd
  refine ⟨hf,?_⟩
  filter_upwards [hf] with w hw
  by_contra hn
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hn
  have h := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r
  exact (lt_irrefl (r : WithTop NNReal)) (hr ▸ h.mpr (hw r))

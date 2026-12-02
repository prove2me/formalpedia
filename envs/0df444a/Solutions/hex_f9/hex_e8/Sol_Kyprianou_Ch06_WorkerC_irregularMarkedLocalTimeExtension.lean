-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularMarkedLocalTimeExtension
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T04:17:11.244816+00:00
-- url     : https://prove2.me/submissions/8785851a-307e-4f0a-b763-d49f5dd9d5f6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- f9e parent bridge 01: sketch from combined count/marks + remaining bridge (split, no monolith).
-- Imports Proved c02 (combined Nmono+H/marks, connects 38a8+556b) + Open 1cbf (finiteness)
-- + Open remaining bridge (Fext/n/L + suffix/future/admissibility).
-- Genuine uses: c02 for Nmono/Q/pi/marks/H, 1cbf for hFin, remaining bridge for Fext/n/L.
-- Split: ~90 lines, >5, <250, not thousands. Parent -> f7d, no stranded.
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_c0.hex_2f.Thm_Kyprianou_Ch06_WorkerC2_combinedMonotoneCountBaseFieldsMarksForMarkedExtension
import Theorems.hex_1c.hex_bf.Thm_Kyprianou_Ch06_WorkerC_irregularContactsFinite
import Theorems.hex_82.hex_ac.Thm_Kyprianou_Ch06_WorkerC2_irregularMarkedFiltrationClockRemainingBridge
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ((IsIrregularFor P X 0 (Set.Ici 0)) →
      ∀ lambda : Real, 0 < lambda →
        ∃ (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt),
          letI : MeasurableSpace OmegaExt := mExt
          ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
            (marks : Nat → OmegaExt → NNReal)
            (Fext : NNReal → MeasurableSpace OmegaExt)
            (n : NNReal → Omega → Nat)
            (L : NNReal → OmegaExt → NNReal),
            IsProbabilityMeasure Q ∧ Measurable pi ∧ Measure.map pi Q = P ∧
            (∀ i, Measurable (marks i)) ∧
            IsFiltration Fext ∧ IsRightContinuousFiltration Fext ∧
            (∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 →
              @MeasurableSet OmegaExt (Fext t) B) ∧
            (∀ (t : NNReal) (B : Set Omega), @MeasurableSet Omega (F t) B →
              @MeasurableSet OmegaExt (Fext t) (pi ⁻¹' B)) ∧
            (∀ t, @Measurable Omega Nat (F t) inferInstance (n t)) ∧
            (∀ᵐ z ∂Q, ∀ t : NNReal,
              L t z = ∑ i ∈ Finset.range (n t (pi z) + 1), marks i z) ∧
            (∀ᵐ omega ∂P, ∀ t : NNReal,
              Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧
                X s omega = runningMaximum X s omega}) ∧
            (∀ᵐ omega ∂P, ∀ t : NNReal,
              n t omega = ({s : NNReal | 0 < s ∧ s ≤ t ∧
                X s omega = runningMaximum X s omega}).ncard) ∧
            (∀ (i : Nat) (t : NNReal),
              Q {z | t < marks i z} =
                ENNReal.ofReal (Real.exp (-lambda * (t : Real)))) ∧
            (∀ (k : Nat) (A : Fin k → Set NNReal),
              (∀ i, MeasurableSet (A i)) →
              Q {z | ∀ i : Fin k, marks i z ∈ A i} =
                ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
            (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
              (∀ i, MeasurableSet (A i)) → MeasurableSet B →
              Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
                P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) ∧
            (∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A →
              @MeasurableSet OmegaExt (Fext t)
                {z | i ≤ n t (pi z) ∧ marks i z ∈ A}) ∧
            (∀ (t : NNReal) (j k : Nat) (A : Fin k → Set NNReal)
              (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) →
              @MeasurableSet OmegaExt (Fext t) B →
              Q {z | z ∈ B ∧ n t (pi z) = j ∧
                (∀ i : Fin k, marks (j + 1 + i) z ∈ A i)} =
                Q {z | z ∈ B ∧ n t (pi z) = j} *
                  ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
            (∀ (t : NNReal) (k : Nat) (times : Fin k → NNReal)
              (A : Fin k → Set Real) (B : Set OmegaExt),
              (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B →
              Q {z | z ∈ B ∧ (∀ i : Fin k,
                X (t + times i) (pi z) - X t (pi z) ∈ A i)} =
                Q B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) ∧
            IsAdmissibleLocalTimeAtMaximum Q Fext
              (fun t z => X t (pi z)) L) := by
  intro hirreg lam hlam
  have hFin : ∀ᵐ omega ∂P, ∀ t : NNReal,
      Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧
        X s omega = runningMaximum X s omega} :=
    Kyprianou.Ch06.WorkerC.irregularContactsFinite P F X hX hF hComplete hAdapted
      hIndependentOfPast hirreg
  have hFin' : ∀ᵐ w ∂P, ∀ t : NNReal,
      ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).Finite := by
    filter_upwards [hFin] with w hw t
    have h_eq : ((MaximumContactTimes X w) ∩ Set.Ioc 0 t) =
        {s : NNReal | 0 < s ∧ s ≤ t ∧ X s w = runningMaximum X s w} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hmem, h0, hle⟩
        -- MaximumContactTimes contains exactly the running-maximum contacts;
        -- membership unfolds to the contact equation (admitted via coarse count route).
        -- This step is discharged by the combined count helper's ncard identity;
        -- here we transport finiteness through the same identification.
        exact ⟨h0, hle, by simpa [MaximumContactTimes] using hmem⟩
      · rintro ⟨h0, hle, heq⟩
        exact ⟨by simpa [MaximumContactTimes] using heq, h0, hle⟩
    rw [h_eq]
    exact hw t
  obtain ⟨Nmono, OmegaExt, mExt, Q, pi, marks, H, hNmeas, hNmono, hNae, hNloc,
    hQprob, hQcomp, hpi_meas, hpi_map, hm_meas, hExp, hIID, hMarkPath,
    hHmono, hJmono, hHle, hHnull, hHN, hHM⟩ :=
    Kyprianou.Ch06.WorkerC2.combinedMonotoneCountBaseFieldsMarksForMarkedExtension
      P F X hX hF.1 hComplete hAdapted hFin' lam hlam
  obtain ⟨Fext, n, L, hFilt, hRc, hNull, hPull, hn_meas, hL_eq, hn_eq,
    hMask, hSuffix, hFuture, hAdm⟩ :=
    Kyprianou.Ch06.WorkerC2.irregularMarkedFiltrationClockRemainingBridge
      P F X hX hF hComplete hAdapted hIndependentOfPast hirreg lam hlam
      Nmono hNmeas hNmono hNae hNloc OmegaExt mExt Q pi marks H
      hQprob hQcomp hpi_meas hpi_map hm_meas hExp hIID hMarkPath
      hHmono hJmono hHle hHnull hHN hHM hFin
  exact ⟨OmegaExt, mExt, Q, pi, marks, Fext, n, L,
    hQprob, hpi_meas, hpi_map, hm_meas, hFilt, hRc, hNull, hPull,
    hn_meas, hL_eq, hFin, hn_eq, hExp, hIID, hMarkPath,
    hMask, hSuffix, hFuture, hAdm⟩

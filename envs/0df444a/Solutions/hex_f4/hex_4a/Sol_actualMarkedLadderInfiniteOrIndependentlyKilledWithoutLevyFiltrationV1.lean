-- Prove2me | solution 1 for actualMarkedLadderInfiniteOrIndependentlyKilledWithoutLevyFiltrationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:52:01.635438+00:00
-- url     : https://prove2.me/submissions/4d4505cc-26c1-4192-ae2d-2a12f8033edd

import Theorems.hex_6d.hex_14.Thm_totalMonotoneClockMeasurableOnCompleteSampleV1
import Theorems.hex_43.hex_ba.Thm_multiplicativeWithTopLifetimeFiniteOrInfiniteAEV1
import Theorems.hex_67.hex_fc.Thm_markedInfiniteLifetimeBivariateSubordinatorWithoutLevyFiltrationV1
import Theorems.hex_5b.hex_3d.Thm_markedFiniteLifetimeStoppedBivariateLawWithoutLevyFiltrationV1
import Theorems.hex_53.hex_ee.Thm_Kyprianou_Ch06_markedKilledLadderRegenerationNatural
import Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_completeRegenerativeFiltration
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
:
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0, 0) ∧
      Monotone (fun t : NNReal => (p t).1) ∧
      Monotone (fun t : NNReal => (p t).2) ∧
      ∀ t : NNReal, ContinuousWithinAt p (Set.Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto p (nhdsWithin t (Set.Iio t)) (nhds x))}
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    IsIndependentlyMarkedMaximumClock P X L →
    ((∀ᵐ w ∂P, totalLocalTime w = ⊤) ∧ IsBivariateSubordinator P ladder) ∨
      (∃ q : Real, 0 < q ∧
        (∀ t : NNReal,
          P {omega | (t : WithTop NNReal) < totalLocalTime omega} =
            ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
        ∃ Q : Measure (Path × NNReal),
          IsProbabilityMeasure Q ∧
          IsBivariateSubordinator Q (fun t z => z.1.1 t) ∧
          (∀ t : NNReal,
            Q {z | t < z.2} =
              ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (NNReal × NNReal)) (B : Set NNReal),
            (∀ i, MeasurableSet (A i)) → MeasurableSet B →
            Q {z | z.2 ∈ B ∧
              (∀ i : Fin k, z.1.1 (times i) ∈ A i)} =
              Q {z | z.2 ∈ B} *
              Q {z | ∀ i : Fin k, z.1.1 (times i) ∈ A i}) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (WithTop NNReal × WithTop NNReal)),
            (∀ i, MeasurableSet (A i)) →
            P {omega | ∀ i : Fin k, killed omega (times i) ∈ A i} =
            Q {z | ∀ i : Fin k,
              (if times i < z.2 then
                (((z.1.1 (times i)).1 : WithTop NNReal),
                 ((z.1.1 (times i)).2 : WithTop NNReal))
               else (⊤, ⊤)) ∈ A i}) ∧
          Measure.map (fun omega => (totalLocalTime omega, killed omega)) P =
            Measure.map (fun z : Path × NNReal =>
              ((z.2 : WithTop NNReal), fun t : NNReal =>
                if t < z.2 then
                  (((z.1.1 t).1 : WithTop NNReal), ((z.1.1 t).2 : WithTop NNReal))
                else (⊤, ⊤))) Q) := by
  classical
  dsimp only
  intro hm
  let total : Omega → WithTop NNReal := fun w =>
    sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ)
  let Y : NNReal → Omega → NNReal × NNReal := fun r w =>
    ((inverseLocalTime L r w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
  let S (r : NNReal) : Set Omega := {w | inverseLocalTime L r w ≠ ⊤}
  obtain ⟨G0,Z,R,hG0,hG0m,hZ,hR,hZY,hRS,hReg0⟩ :=
    Kyprianou.Ch06.markedKilledLadderRegenerationNatural P F X L hX hLocal hm
  obtain ⟨G,hG,hGm,hY,hS,hReg⟩ :=
    Kyprianou.Ch06.WorkerC.completeRegenerativeFiltration P G0 hG0 hG0m Z Y R S hZ hR hZY hRS hReg0
  have hTot : Measurable total :=
    totalMonotoneClockMeasurableOnCompleteSampleV1 P L
      (fun t => (hLocal.2.2.1 t).mono (hLocal.1.2 t) le_rfl)
      (hLocal.2.2.2.1.mono (fun _ h => h.2.1))
  have hEq (r : NNReal) : {w | (r : WithTop NNReal) < total w} = S r := by
    ext w
    exact (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r
  have hMul (s t : NNReal) : P {w | ((s+t : NNReal) : WithTop NNReal) < total w} =
      P {w | (s : WithTop NNReal) < total w} * P {w | (t : WithTop NNReal) < total w} := by
    simp only [hEq]
    simpa using hReg s t univ (@MeasurableSet.univ Omega (G s)) univ MeasurableSet.univ
  rcases multiplicativeWithTopLifetimeFiniteOrInfiniteAEV1 P total hTot hMul with hInf|hFin
  · have hn : ∀ᵐ w ∂P, ∀ t, inverseLocalTime L t w ≠ ⊤ := by
      filter_upwards [hInf] with w hw
      intro r
      apply (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r |>.mp
      change (r : WithTop NNReal) < total w
      rw [hw]
      exact WithTop.coe_lt_top _
    exact Or.inl ⟨hInf,markedInfiniteLifetimeBivariateSubordinatorWithoutLevyFiltrationV1 P F X L hX hLocal hm hn⟩
  · exact Or.inr (markedFiniteLifetimeStoppedBivariateLawWithoutLevyFiltrationV1 P F X L hX hLocal hm hFin)

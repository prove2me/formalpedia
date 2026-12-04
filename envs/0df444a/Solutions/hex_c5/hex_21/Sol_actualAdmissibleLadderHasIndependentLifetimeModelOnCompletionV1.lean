-- Prove2me | solution 1 for actualAdmissibleLadderHasIndependentLifetimeModelOnCompletionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:08:19.043334+00:00
-- url     : https://prove2.me/submissions/b55d6b47-97b0-4980-86df-8e76a02b3d44

import Theorems.hex_e7.hex_75.Thm_actualRegularAdmissibleMaximumClockHasCompatibleFiltrationOnCompletionV1
import Theorems.hex_f4.hex_4a.Thm_actualMarkedLadderInfiniteOrIndependentlyKilledWithoutLevyFiltrationV1
import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_6d.hex_14.Thm_totalMonotoneClockMeasurableOnCompleteSampleV1
import Theorems.hex_ea.hex_69.Thm_noKillingLadderHasOriginNormalizedIndependentModelV1
import Theorems.hex_0c.hex_46.Thm_Kyprianou_Ch06_closedEntranceZeroOneWithoutCompleteness
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Theorems.hex_53.hex_ee.Thm_Kyprianou_Ch06_markedKilledLadderRegenerationNatural
import Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_completeRegenerativeFiltration
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- An arbitrary actual admissible maximum clock on an arbitrary
probability space has a genuine independent lifetime model on the
completion. This preserves the joint raw stopped path and lifetime. -/
theorem solution
    {Omega : Type} [m : MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    let Ω := NullMeasurableSpace Omega P
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let Y (t : NNReal) (w : Ω) :=
      ((inverseLocalTime L t w).untopD 0,
        (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
    let A (w : Ω) (t : NNReal) :=
      if (t:WithTop NNReal) < D w then
        (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤)
    Measurable D ∧ Measurable A ∧
      ∃ (Γ : Type) (mΓ : MeasurableSpace Γ),
        letI : MeasurableSpace Γ := mΓ
        ∃ (Q : Measure Γ) (Z : NNReal → Γ → NNReal × NNReal)
            (E : Γ → WithTop NNReal) (η : ℝ),
          IsProbabilityMeasure Q ∧ IsBivariateSubordinator Q Z ∧
          (∀ w, Z 0 w = (0,0)) ∧ Measurable E ∧ 0 ≤ η ∧
          (η = 0 → ∀ w, E w = ⊤) ∧ IndepFun E (fun w t => Z t w) Q ∧
          (∀ t : NNReal, Q {w | (t:WithTop NNReal) < E w} =
            ENNReal.ofReal (Real.exp (-η*(t:ℝ)))) ∧
          Measure.map (fun w => (D w,A w)) P.completion =
            Measure.map (fun w => (E w,fun t : NNReal =>
              if (t:WithTop NNReal) < E w then
                (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal))
              else (⊤,⊤))) Q := by
  classical
  dsimp only
  let Ω := NullMeasurableSpace Omega P
  let R := P.completion
  letI : IsProbabilityMeasure R := ⟨measure_univ (μ := P)⟩
  letI : R.IsComplete := Measure.completion.isComplete P
  let X' (t : NNReal) (w : Ω) := X t w
  let L' (t : NNReal) (w : Ω) := L t w
  let F' (t : NNReal) : MeasurableSpace Ω := F t
  let D (w : Ω) := sSup ((fun t : NNReal => (L' t w:WithTop NNReal)) '' univ)
  let Y (t : NNReal) (w : Ω) := ((inverseLocalTime L' t w).untopD 0,
    (runningMaximum X' ((inverseLocalTime L' t w).untopD 0) w).toNNReal)
  let A (w : Ω) (t : NNReal) := if (t:WithTop NNReal) < D w then
    (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤)
  let Path := {p : NNReal → NNReal × NNReal //
    p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧ Monotone (fun t => (p t).2) ∧
    ∀ t : NNReal, ContinuousWithinAt p (Ici t) t ∧
      (t = 0 ∨ ∃ v : NNReal × NNReal,Tendsto p (𝓝[<] t) (𝓝 v))}
  let S (Q : Measure (Path × NNReal)) (η : ℝ) : Prop :=
    IsProbabilityMeasure Q ∧ IsBivariateSubordinator Q (fun t z => z.1.1 t) ∧
    (∀ t : NNReal, Q {z | t < z.2} = ENNReal.ofReal (Real.exp (-η*(t:ℝ)))) ∧
    (∀ (k : Nat) (times : Fin k → NNReal) (B : Fin k → Set (NNReal × NNReal))
        (J : Set NNReal), (∀ i, MeasurableSet (B i)) → MeasurableSet J →
        Q {z | z.2 ∈ J ∧ (∀ i, z.1.1 (times i) ∈ B i)} =
          Q {z | z.2 ∈ J} * Q {z | ∀ i, z.1.1 (times i) ∈ B i}) ∧
    Measure.map (fun w => (D w,A w)) R =
      Measure.map (fun z : Path × NNReal =>
        ((z.2:WithTop NNReal),fun t : NNReal => if t < z.2 then
          (((z.1.1 t).1:WithTop NNReal),((z.1.1 t).2:WithTop NNReal))
        else (⊤,⊤))) Q
  have hMain :
      Measurable D ∧ Measurable A ∧
      ((∀ᵐ w ∂ R, D w = ⊤) ∧ IsBivariateSubordinator R Y ∨
      ∃ η : ℝ, 0 < η ∧ ∃ Q : Measure (Path × NNReal), S Q η) := by
    rcases Kyprianou.Ch06.closedEntranceZeroOneWithoutCompleteness P X hX with hreg|hirr
    · obtain ⟨hX',G,hLG,hGC,hAdapt,hInc⟩ :=
        actualRegularAdmissibleMaximumClockHasCompatibleFiltrationOnCompletionV1 P F X L hX hreg hL
      obtain ⟨hD,hA,_,hZ,hI,hF⟩ :=
        Kyprianou.Ch06.ascendingLadderSubordinatorDichotomyV3 R (fun t => G t) X' L'
          hX' hLG hGC hAdapt hInc
      refine ⟨hD,hA,?_⟩
      rcases hZ with hz|ho
      · obtain ⟨hFin,hSub⟩ := hI hz
        refine Or.inl ⟨?_,hSub⟩
        filter_upwards [hFin] with w hw
        by_contra hn
        obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hn
        have hi := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L' w).2 s
        have H := hi.mpr (hw s)
        change (s:WithTop NNReal) < D w at H
        rw [← hs] at H
        exact (lt_irrefl _) H
      · rcases hF ho with ⟨_,hInf,hSub⟩|⟨η,hη,_,Q,hQ,hSub,hS,hJ,_,hLaw⟩
        · exact Or.inl ⟨hInf,hSub⟩
        · exact Or.inr ⟨η,hη,Q,hQ,hSub,hS,hJ,hLaw⟩
    · let pi : Ω → Omega := fun w => w
      have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
      have hmap : Measure.map pi R = P := by
        ext B hB
        rw [Measure.map_apply hpi hB]
        rfl
      have hX' : IsRealLevyProcess R X' :=
        realLevyProcessPullsBackAlongMeasurePreservingV1 P R pi ⟨hpi,hmap⟩ X hX
      have hL' : IsAdmissibleLocalTimeAtMaximum R F' X' L' :=
        admissibleLocalTimePreservedByMeasureCompletionV1 P F X L hL
      have hirr' : IsIrregularFor R X' 0 (Ici 0) := hirr
      have hmk := hL'.2.2.2.2.2.2.2 hirr'
      have hSplit :=
        actualMarkedLadderInfiniteOrIndependentlyKilledWithoutLevyFiltrationV1 R F' X' L' hX' hL' hmk
      have hD : Measurable D :=
        totalMonotoneClockMeasurableOnCompleteSampleV1 R L'
          (fun t => (hL'.2.2.1 t).mono (hL'.1.2 t) le_rfl)
          (hL'.2.2.2.1.mono (fun _ hw => hw.2.1))
      let Surv (t : NNReal) : Set Ω := {w | inverseLocalTime L' t w ≠ ⊤}
      obtain ⟨G₀,Z₀,T₀,hG₀,hG₀m,hZ₀,hT₀,hZY,hTS,hReg₀⟩ :=
        Kyprianou.Ch06.markedKilledLadderRegenerationNatural R F' X' L' hX' hL' hmk
      obtain ⟨H,hH,hHm,hYm,hSm,hReg⟩ :=
        Kyprianou.Ch06.WorkerC.completeRegenerativeFiltration
          R G₀ hG₀ hG₀m Z₀ Y T₀ Surv hZ₀ hT₀ hZY hTS hReg₀
      have hY (t : NNReal) : Measurable (Y t) := (hYm t).mono (hHm t) le_rfl
      have hA : Measurable A := by
        apply measurable_pi_lambda
        intro t
        exact Measurable.ite (hD measurableSet_Ioi)
          ((WithTop.measurable_coe.comp (hY t).fst).prodMk
            (WithTop.measurable_coe.comp (hY t).snd)) measurable_const
      refine ⟨hD,hA,?_⟩
      rcases hSplit with h|⟨η,hη,_,Q,hQ,hSub,hS,hJ,_,hLaw⟩
      · exact Or.inl h
      · exact Or.inr ⟨η,hη,Q,hQ,hSub,hS,hJ,hLaw⟩
  rcases hMain with ⟨hD,hA,hInf|⟨η,hη,Q,hQ,hZ,hS,hJ,hRaw⟩⟩
  · obtain ⟨hInf,hY⟩ := hInf
    let Z (t : NNReal) (w : Ω) := if t = 0 then (0,0) else Y t w
    obtain ⟨hZ,h0,hE,hS,hInd,hRaw⟩ := noKillingLadderHasOriginNormalizedIndependentModelV1 R D Y hInf hY
    exact ⟨hD,hA,Ω,inferInstance,R,Z,(fun _ => ⊤),0,inferInstance,hZ,h0,hE,le_rfl,
      (fun _ _ => rfl),hInd,hS,hRaw⟩
  · letI : IsProbabilityMeasure Q := hQ
    let E (w : Path × NNReal) : WithTop NNReal := w.2
    let Z (t : NNReal) (w : Path × NNReal) := w.1.1 t
    have hE : Measurable E := WithTop.measurable_coe.comp measurable_snd
    have hInd := Kyprianou.Ch06.Bridges.finiteCylindersImplyPathIndependence Q Z
      (fun w => w.2) hZ.1 measurable_snd hJ
    refine ⟨hD,hA,Path × NNReal,inferInstance,Q,Z,E,η,hQ,hZ,(fun w => w.1.2.1),
      hE,hη.le,(fun h _ => (hη.ne' h).elim), hInd.comp WithTop.measurable_coe measurable_id,?_,?_⟩
    · intro t
      simpa only [E,WithTop.coe_lt_coe] using hS t
    · change Measure.map (fun w => (D w,A w)) R =
          Measure.map (fun w => (E w,fun t : NNReal => if (t:WithTop NNReal) < E w then
            (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal)) else (⊤,⊤))) Q
      refine hRaw.trans (Measure.map_congr (Eventually.of_forall fun w => ?_))
      refine Prod.ext rfl ?_
      funext t
      by_cases ht : t < w.2
      · have hh : (t:WithTop NNReal) < E w := WithTop.coe_lt_coe.mpr ht
        simp only [if_pos ht,if_pos hh,Z]
      · have hh : ¬ (t:WithTop NNReal) < E w := fun h => ht (WithTop.coe_lt_coe.mp h)
        simp only [if_neg ht,if_neg hh]

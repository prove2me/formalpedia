-- Prove2me | solution 1 for actualLadderHeightHasGenuineKilledStoppedModelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:43:00.63343+00:00
-- url     : https://prove2.me/submissions/9c9072ad-ddf5-442e-8ec5-a3a0c24d013f

import Mathlib
import Theorems.hex_ea.hex_d1.Thm_realKilledLaplaceTripletOfNNRealHeightV1
import Theorems.hex_ea.hex_6a.Thm_Kyprianou_Ch06_Bridges_subordinatorToPublished
import Theorems.hex_3a.hex_89.Thm_Kyprianou_Ch06_WorkerC_jointKilledCylinderMeasureExt
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_97.hex_d5.Thm_Kyprianou_Ch06_Bridges_bivariateProjectionSubordinator
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

private theorem independentLifetimeFromFiniteCylinderFactorizationV1
    {Ω T S I : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → T) (Y : I → Ω → S)
    (hD : Measurable D) (hY : ∀ t, Measurable (Y t))
    (h : ∀ (k : ℕ) (times : Fin k → I) (A : Fin k → Set S) (B : Set T),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | D w ∈ B ∧ ∀ i, Y (times i) w ∈ A i} =
        P {w | D w ∈ B} * P {w | ∀ i, Y (times i) w ∈ A i}) :
    IndepFun D (fun w t => Y t w) P := by
  have hYm : Measurable (fun w t => Y t w) := measurable_pi_lambda _ hY
  apply (indepFun_iff_map_prod_eq_prod_map_map hD.aemeasurable hYm.aemeasurable).2
  haveI : IsProbabilityMeasure (P.map D) := Measure.isProbabilityMeasure_map hD.aemeasurable
  haveI : IsProbabilityMeasure (P.map (fun w t => Y t w)) := Measure.isProbabilityMeasure_map hYm.aemeasurable
  haveI : IsProbabilityMeasure (P.map (fun w => (D w,fun t => Y t w))) :=
    Measure.isProbabilityMeasure_map (hD.prodMk hYm).aemeasurable
  apply Kyprianou.Ch06.WorkerC.jointKilledCylinderMeasureExt
  intro k times A B hA hB
  let C : Set (I → S) := {f | ∀ i, f (times i) ∈ A i}
  have hc : MeasurableSet C := by
    rw [show C = ⋂ i, (fun f : I → S => f (times i)) ⁻¹' A i from by ext f; simp [C]]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ (hA i)
  change (P.map (fun w => (D w,fun t => Y t w))) (B ×ˢ C) =
    ((P.map D).prod (P.map (fun w t => Y t w))) (B ×ˢ C)
  rw [Measure.map_apply (hD.prodMk hYm) (hB.prod hc),Measure.prod_prod,
    Measure.map_apply hD hB,Measure.map_apply hYm hc]
  exact h k times A B hA hB

private theorem scalarHeightKilledTripletWithIndependentLifetimeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : NNReal → Ω → NNReal)
    (hH : IsSubordinatorProcess P (fun t w => (H t w : ℝ)))
    (hHm : ∀ t, Measurable (H t)) (hHz : ∀ᵐ w ∂P, H 0 w = 0)
    (D : Ω → WithTop NNReal) (η : ℝ) (hη : 0 ≤ η) (hD : Measurable D)
    (hTop : η = 0 → ∀ w, D w = ⊤)
    (hTail : ∀ t : NNReal, P {w | (t : WithTop NNReal) < D w} =
      ENNReal.ofReal (Real.exp (-η * (t : ℝ))))
    (hInd : IndepFun D (fun w t => H t w) P) :
    let H₀ := fun t w => if t = 0 then (0 : NNReal) else H t w
    (∀ᵐ w ∂P, ∀ t, H₀ t w = H t w) ∧
    IsKilledSubordinator P (fun t w => (H₀ t w : ℝ)) D η ∧
    ∃ (d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ), IsKilledLaplaceTriplet η d Pi Φ ∧
      ∀ (t : NNReal) (q : ℝ), 0 ≤ q →
        (∫ w, Real.exp (-q * (H₀ t w : ℝ)) ∂P) = Real.exp (-(t : ℝ) * (Φ q-η)) := by
  classical
  dsimp only
  let H₀ := fun t w => if t = 0 then (0 : NNReal) else H t w
  have hae : ∀ᵐ w ∂P, ∀ t, H₀ t w = H t w := by
    filter_upwards [hHz] with w hw t
    by_cases ht : t = 0 <;> simp [H₀,ht,hw]
  have hl : Kyprianou.Ch03.IsSubordinator P (fun t w => (H₀ t w : ℝ)) := by
    convert Bridges.subordinatorToPublished P (fun t w => (H t w : ℝ)) hH using 1
    ext t w
    by_cases ht : t = 0 <;> simp [H₀,ht]
  let K (f : NNReal → NNReal) (t : NNReal) := if t = 0 then (0:ℝ) else (f t : ℝ)
  have hk : Measurable K := by
    apply measurable_pi_lambda
    intro t
    by_cases ht : t = 0
    · simp [K,ht]
    · simp only [K,ht,if_false]
      exact NNReal.continuous_coe.measurable.comp (show Measurable (fun f : NNReal → NNReal => f t) from measurable_pi_apply t)
  have hi := hInd.comp measurable_id hk
  have hind : IndepFun D (fun w t => (H₀ t w : ℝ)) P := by
    have he : K ∘ (fun w t => H t w) = (fun w t => (H₀ t w : ℝ)) := by
      funext w t
      by_cases ht : t = 0 <;> simp [K,H₀,ht]
    simpa only [Function.id_comp, he] using hi
  refine ⟨hae,⟨hl,hη,hD,hTop,hTail,hind⟩,?_⟩
  obtain ⟨d,Pi,Φ,hTrip,hLap⟩ := realKilledLaplaceTripletOfNNRealHeightV1 P H hH η hη
  refine ⟨d,Pi,Φ,hTrip,fun t q hq => ?_⟩
  rw [← hLap t q hq]
  apply integral_congr_ae
  filter_upwards [hae] with w hw
  change Real.exp (-q * (H₀ t w : ℝ)) = _
  rw [hw t]

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i}) :
    let D := fun w => sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ)
    let H := fun t w => (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal
    let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      (H t w : WithTop NNReal) else ⊤)
    Measurable K ∧
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (Q : Measure Ω') (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        ∃ (G : NNReal → Ω' → NNReal) (E : Ω' → WithTop NNReal)
          (η d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ),
          IsKilledSubordinator Q (fun t w => (G t w : ℝ)) E η ∧
          IsKilledLaplaceTriplet η d Pi Φ ∧
          (∀ (t : NNReal) (q : ℝ), 0 ≤ q →
            (∫ w, Real.exp (-q * (G t w : ℝ)) ∂Q) = Real.exp (-(t : ℝ) * (Φ q-η))) ∧
          (∀ w, G 0 w = 0) ∧
          (∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => G u w) (Ici t) t) ∧
          let K' := fun w => (E w,fun t : NNReal => if (t : WithTop NNReal) < E w then
            (G t w : WithTop NNReal) else ⊤)
          Measurable K' ∧ P.map K = Q.map K' := by
  classical
  dsimp only
  let D := fun w => sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ)
  let S := fun t w => ((inverseLocalTime L t w).untopD 0,
    (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
  let J := fun (w : Ω) (t : NNReal) => if (t : WithTop NNReal) < D w then
    (((S t w).1 : WithTop NNReal),((S t w).2 : WithTop NNReal))
    else (⊤,⊤)
  let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      ((S t w).2 : WithTop NNReal) else ⊤)
  let proj := fun z : WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal) =>
    (z.1,fun t : NNReal => (z.2 t).2)
  have hp : Measurable proj := measurable_fst.prodMk
    (measurable_pi_lambda _ fun t => ((measurable_pi_apply t).comp measurable_snd).snd)
  obtain ⟨hD,hJ,hFin,hDich,hUn,hBound⟩ :=
    ascendingLadderSubordinatorDichotomyV3 P F X L hX hL hC hA hI
  have hK : Measurable K := by
    change Measurable (fun w => D w) at hD
    change Measurable J at hJ
    convert hp.comp (hD.prodMk hJ) using 1
    ext w t <;> simp only [Function.comp_apply,proj,K,J] <;> split_ifs <;> rfl
  refine ⟨hK,?_⟩
  let Out : Prop :=
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (Q : Measure Ω') (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        ∃ (G : NNReal → Ω' → NNReal) (E : Ω' → WithTop NNReal)
          (η d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ),
          IsKilledSubordinator Q (fun t w => (G t w : ℝ)) E η ∧
          IsKilledLaplaceTriplet η d Pi Φ ∧
          (∀ (t : NNReal) (q : ℝ), 0 ≤ q →
            (∫ w, Real.exp (-q * (G t w : ℝ)) ∂Q) = Real.exp (-(t : ℝ) * (Φ q-η))) ∧
          (∀ w, G 0 w = 0) ∧
          (∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => G u w) (Ici t) t) ∧
          let K' := fun w => (E w,fun t : NNReal => if (t : WithTop NNReal) < E w then
            (G t w : WithTop NNReal) else ⊤)
          Measurable K' ∧ P.map K = Q.map K'
  change Out
  have finish {Ω' : Type} [m' : MeasurableSpace Ω'] (Q : Measure Ω') [hQ : IsProbabilityMeasure Q]
      (B : NNReal → Ω' → NNReal × NNReal) (hB : IsBivariateSubordinator Q B)
      (E : Ω' → WithTop NNReal) (η : ℝ) (hη : 0 ≤ η) (hE : Measurable E)
      (hTop : η = 0 → ∀ w, E w = ⊤)
      (hTail : ∀ t : NNReal, Q {w | (t : WithTop NNReal) < E w} =
        ENNReal.ofReal (Real.exp (-η * (t : ℝ))))
      (hInd : IndepFun E (fun w t => B t w) Q)
      (hLaw : P.map K = Q.map (fun w => (E w, fun t : NNReal =>
        if (t : WithTop NNReal) < E w then ((B t w).2 : WithTop NNReal) else ⊤))) :
      Out := by
    let H := fun t w => (B t w).2
    have hp2 : Continuous (fun z : NNReal × NNReal => (z.2 : ℝ)) :=
      NNReal.continuous_coe.comp continuous_snd
    have hm2 : Monotone (fun z : NNReal × NNReal => (z.2 : ℝ)) :=
      fun _ _ h => NNReal.coe_le_coe.mpr h.2
    have hsub : IsSubordinatorProcess Q (fun t w => (H t w : ℝ)) := by
      apply Bridges.bivariateProjectionSubordinator Q B hB _ hp2 hm2 rfl
      intro a b hab
      exact NNReal.coe_sub hab.2
    have hHm (t : NNReal) : Measurable (H t) := (hB.1 t).snd
    have hHz : ∀ᵐ w ∂Q, H 0 w = 0 := by
      filter_upwards [hB.2.1] with w hw
      exact congrArg Prod.snd hw
    let project (f : NNReal → NNReal × NNReal) := fun t => (f t).2
    have hpj : Measurable project := measurable_pi_lambda _
      (fun t => (measurable_pi_apply t).snd)
    have hind0 : IndepFun E (fun w t => H t w) Q :=
      hInd.comp measurable_id hpj
    obtain ⟨hae,hKill,d,Pi,Φ,hTrip,hLap⟩ :=
      scalarHeightKilledTripletWithIndependentLifetimeV1 Q H hsub hHm hHz E η hη hE hTop hTail hind0
    let G := fun t w => if t = 0 then (0 : NNReal) else H t w
    have hg (t : NNReal) : Measurable (G t) := by
      by_cases ht : t = 0 <;> simp [G,ht,hHm]
    have hKg : Measurable (fun w => (E w,fun t : NNReal => if (t : WithTop NNReal) < E w then
            (G t w : WithTop NNReal) else ⊤)) :=
      hE.prodMk (measurable_pi_lambda _ fun t => Measurable.ite
        (measurableSet_lt measurable_const hE) (WithTop.measurable_coe.comp (hg t)) measurable_const)
    have hGR : ∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => G u w) (Ici t) t := by
      filter_upwards [hae,hB.2.2.2.2.2] with w hw hb t
      have he : (fun u => G u w) = (fun u => (B u w).2) := funext hw
      rw [he]
      exact (hb t).1.snd
    refine ⟨Ω',m',Q,hQ,G,E,η,d,Pi,Φ,hKill,hTrip,hLap,(by intro w; simp [G]),hGR,hKg,hLaw.trans ?_⟩
    apply Measure.map_congr
    filter_upwards [hae] with w hw
    congr 1
    funext t
    change (if (t : WithTop NNReal) < E w then (H t w : WithTop NNReal) else ⊤) =
      if (t : WithTop NNReal) < E w then (G t w : WithTop NNReal) else ⊤
    rw [show G t w = H t w from hw t]
  have hNoKill (hDtop : ∀ᵐ w ∂P, D w = ⊤) (hS : IsBivariateSubordinator P S) : Out := by
    apply finish P S hS (fun _ => ⊤) 0 (le_refl _) measurable_const (fun _ _ => rfl)
    · intro t
      rw [show {w : Ω | (t : WithTop NNReal) < ⊤} = univ from
        Set.eq_univ_of_forall (fun _ => WithTop.coe_lt_top _)]
      simp
    · exact indepFun_const_left _ _
    · apply Measure.map_congr
      filter_upwards [hDtop] with w hw
      simp only [K,hw,WithTop.coe_lt_top,if_true]
  rcases hDich with hd | hd
  · obtain ⟨hAll,hS⟩ := hUn hd
    apply hNoKill _ hS
    filter_upwards [hAll] with w hw
    by_contra hn
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hn
    exact (lt_irrefl ((r : NNReal) : WithTop NNReal))
      (hr.symm ▸ ((WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r).2 (hw r))
  · rcases hBound hd with ⟨_,hDT,hS⟩ |
      ⟨η,hη,_,Q,hQ,hS,hQt,hRect,_,hLaw⟩
    · exact hNoKill hDT hS
    · letI := hQ
      let Path := {p : NNReal → NNReal × NNReal //
        p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧ Monotone (fun t => (p t).2) ∧
        ∀ t, ContinuousWithinAt p (Ici t) t ∧
          (t = 0 ∨ ∃ x : NNReal × NNReal, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
      let B := fun (t : NNReal) (w : Path × NNReal) => w.1.1 t
      let E := fun (w : Path × NNReal) => (w.2 : WithTop NNReal)
      have hmE : Measurable E := WithTop.measurable_coe.comp measurable_snd
      have hi : IndepFun (fun w => w.2) (fun w t => B t w) Q :=
        independentLifetimeFromFiniteCylinderFactorizationV1 Q _ B measurable_snd hS.1 hRect
      have hi' : IndepFun E (fun w t => B t w) Q :=
        hi.comp WithTop.measurable_coe measurable_id
      let J' := fun (w : Path × NNReal) (t : NNReal) => if t < w.2 then
        (((B t w).1 : WithTop NNReal),((B t w).2 : WithTop NNReal)) else (⊤,⊤)
      have hmB : Measurable J' :=
        measurable_pi_lambda _ fun t => Measurable.ite (measurableSet_lt measurable_const measurable_snd)
          ((WithTop.measurable_coe.comp (hS.1 t).fst).prodMk
            (WithTop.measurable_coe.comp (hS.1 t).snd)) measurable_const
      refine finish Q B hS E η hη.le hmE (fun he => False.elim (hη.ne' he)) ?_ hi' ?_
      · simpa only [E,WithTop.coe_lt_coe] using hQt
      · have h := congrArg (Measure.map proj) hLaw
        change Measure.map proj (P.map (fun w => (D w,J w))) =
          Measure.map proj (Q.map (fun w => (E w,J' w))) at h
        rw [Measure.map_map hp (hD.prodMk hJ),Measure.map_map hp (hmE.prodMk hmB)] at h
        have hl : K = proj ∘ (fun w => (D w,J w)) := by
          funext w
          apply Prod.ext
          · rfl
          · funext t
            simp only [Function.comp_apply,proj,K,J]
            split_ifs <;> rfl
        have hr : (fun w => (E w,fun t : NNReal =>
            if (t : WithTop NNReal) < E w then ((B t w).2 : WithTop NNReal) else ⊤)) =
            proj ∘ (fun w => (E w,J' w)) := by
          funext w
          apply Prod.ext
          · rfl
          · funext t
            simp only [Function.comp_apply,proj,J',E,WithTop.coe_lt_coe]
            split_ifs <;> rfl
        rw [hl,hr]
        exact h


-- Prove2me | solution 1 for sourceLevyItoFiniteRemainderAndActualLargeJumpsV3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:05:01.70502+00:00
-- url     : https://prove2.me/submissions/b9d040b4-0d87-4438-adc2-37bc74c7a4b8

import Mathlib
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_ec.hex_ab.Thm_Kyprianou_Ch02_levyWholePathLawEqOfMarginalLawsV1
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Theorems.hex_1f.hex_b6.Thm_LevyStochCalc_Brownian_BrownianMotion_hasLaw_eval_readable
import Theorems.hex_5c.hex_06.Thm_Kyprianou_largeJumpProcessLevy
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem nativeIsLevyProcessGivesMeasurableRealLevyProcessV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : NNReal → Ω → Real)
    (hm : ∀ t, Measurable (X t)) (h : ProbabilityTheory.IsLevyProcess X P) :
    Kyprianou.Ch06.IsRealLevyProcess P X := by
  refine ⟨hm, Eventually.of_forall (fun w => congrFun h.start_zero w),?_,?_,?_⟩
  · intro s t
    have hmap := (h.stationary_increments s t).map_eq
    have he : increment X 0 t = X t := by
      funext w
      change X t w - X 0 w = _
      rw [congrFun h.start_zero w]
      simp
    rw [he] at hmap
    exact hmap
  · intro n ts hts A hA
    have hi := h.indep_increments n ts hts.monotone
    have hi' : iIndepFun (fun i : Fin n => fun w => X (ts i.succ) w - X (ts i.castSucc) w) P := hi
    have hh := hi'.measure_inter_preimage_eq_mul Finset.univ (sets := A) (fun i _ => hA i)
    have hs : (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        (fun w => X (ts i.succ) w - X (ts i.castSucc) w) ⁻¹' A i) =
        {w | ∀ i : Fin n, X (ts i.succ) w - X (ts i.castSucc) w ∈ A i} := by
      ext w
      simp only [mem_iInter, Finset.mem_univ, true_implies, mem_preimage, mem_ofPred_eq]
    rw [hs] at hh
    exact hh
  · filter_upwards [h.cadlag_ae] with w hw
    intro t
    exact ⟨(hw t).1,Or.inr (hw t).2⟩

theorem nativeLevyFiniteMomentNormalisedBoundV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real) (hm : ∀ t, Measurable (X t))
    (h : ProbabilityTheory.IsLevyProcess X P) (hInt : Integrable (X 1) P) :
    ∀ᵐ w ∂P, ∃ K : Real, ∀ᶠ t : NNReal in atTop, |X t w / (t:Real)| ≤ K := by
  have hlln := Kyprianou.Ch07.finiteMeanContinuousTimeLevyStrongLaw P X
    (nativeIsLevyProcessGivesMeasurableRealLevyProcessV2 P X hm h) hInt.abs
  filter_upwards [hlln] with w hw
  let q := |∫ w, X 1 w ∂ P|
  have hab : Tendsto (fun t : NNReal => |X t w / (t:Real)|) atTop (nhds q) :=
    continuous_abs.continuousAt.tendsto.comp hw
  have ht := hab.eventually (gt_mem_nhds (show q < q+1 by linarith))
  exact ⟨q+1, ht.mono fun _ hh => hh.le⟩


theorem realNativeMarginalsDetermineWholeLawV3
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (Z : NNReal → Ξ → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) (hZ : IsLevyProcess Z Q)
    (hM : ∀ t, P.map (X t) = Q.map (Z t)) :
    P.map (fun w t => X t w) = Q.map (fun w t => Z t w) := by
  have ha := Kyprianou.Ch06.zeroTimeNormalisationAeEq P X hX.2.1
  let U : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
  have hu : IsLevyProcess U P :=
    Kyprianou.Ch06.realLevyComponentsToPublished P X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2
  calc
    _ = P.map (fun w t => U t w) := (Measure.map_congr (ha.mono fun w hw => funext hw)).symm
    _ = _ := Kyprianou.Ch02.levyWholePathLawEqOfMarginalLawsV1 P Q U Z hu hZ
      (fun t => (Measure.map_congr (ha.mono fun w hw => hw t)).trans (hM t))

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (σ2 : NNReal) (nu : Measure ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b σ2 nu) :
    ∃ (Ξ : Type) (m : MeasurableSpace Ξ),
      letI := m
      ∃ (Q : Measure Ξ) (pQ : IsProbabilityMeasure Q), letI := pQ
      ∃ (R L : NNReal → Ξ → ℝ),
        (∀ t, Measurable (R t)) ∧ IsLevyProcess L Q ∧
        IndepFun (fun w t => R t w) (fun w t => L t w) Q ∧
        Integrable (R 1) Q ∧
        (∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun s => R s w) (Ici t) t) ∧
        (∀ᵐ w ∂Q, ∃ K : ℝ, ∀ᶠ t : NNReal in atTop, |R t w/(t:ℝ)| ≤ K) ∧
        P.map (fun w t => X t w) = Q.map (fun w t => R t w + L t w) ∧
        ∀ t : NNReal, ∀ ξ : ℝ, charFun (Q.map (L t)) ξ =
        Complex.exp (((t:ℝ):ℂ) * ∫ x in {x : ℝ | 1 ≤ |x|},
          (Complex.exp (Complex.I * (((ξ*x : ℝ):ℂ))) - 1) ∂nu) := by
  classical
  obtain ⟨T,hb,hv,hπ,hChar⟩ := Kyprianou.Ch06.Bridges.tripletToPublished P X b σ2 nu hX.1 hT
  obtain ⟨b0,s0,pi0,hπ0⟩ := T
  change b0 = b at hb
  change s0 = σ2 at hv
  change pi0 = nu at hπ
  subst b0 s0 pi0
  let σ := NNReal.sqrt σ2
  have hσ : σ^2=σ2 := NNReal.sq_sqrt σ2
  obtain ⟨si,Ξ,m,Q,pQ,B,N,G,L,S,ℱ,hG,hL,hGl,hLl,hSl,_,hMart,hLp,hSpath,
    hSc,hI,hTot,hTc⟩ := Kyprianou.levyItoDecompositionCorrected (-b) σ nu hπ0
  letI : SigmaFinite nu := si
  letI : MeasurableSpace Ξ := m
  letI : IsProbabilityMeasure Q := pQ
  have hGm (t : NNReal) : Measurable (G t) := by
    rw [show G t = fun w => (σ:ℝ) * B.W (t : ℝ) w - (-b) * (t : ℝ) from funext (hG t)]
    exact (measurable_const.mul (B.measurable_eval _)).sub measurable_const
  have hSm (t : NNReal) : Measurable (S t) :=
    ((hMart.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hGI : Integrable (G 1) Q := by
    obtain ⟨_,hWL⟩ := LevyStochCalc.Brownian.BrownianMotion.hasLaw_eval_readable B (1:NNReal)
    have hW : Integrable (B.W ((1:NNReal):ℝ)) Q := by
      have hm : Integrable id (Q.map (B.W ((1:NNReal):ℝ))) := by
        rw [hWL]
        exact (ProbabilityTheory.memLp_id_gaussianReal (1:NNReal)).integrable (by norm_num)
      exact (integrable_map_measure (by fun_prop) (B.measurable_eval _).aemeasurable).mp hm
    rw [show G 1 = fun w => (σ:ℝ) * B.W ((1:NNReal):ℝ) w - (-b) * ((1:NNReal):ℝ) from funext (hG 1)]
    exact (hW.const_mul _).sub (integrable_const _)
  have hSI : Integrable (S 1) Q := (hLp 1).integrable (by norm_num)
  let R (t : NNReal) (w : Ξ) := G t w + S t w
  have hRm (t : NNReal) : Measurable (R t) := (hGm t).add (hSm t)
  have hRl : ∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun s => R s w) (Ici t) t := by
    filter_upwards [hGl.cadlag_ae,hSl.cadlag_ae] with w hg hs t
    exact ((hg t).1).add (hs t).1
  have hRb : ∀ᵐ w ∂Q, ∃ K : ℝ, ∀ᶠ t : NNReal in atTop, |R t w/(t:ℝ)| ≤ K := by
    filter_upwards [nativeLevyFiniteMomentNormalisedBoundV2 Q G hGm hGl hGI,
      nativeLevyFiniteMomentNormalisedBoundV2 Q S hSm hSl hSI] with w hg hs
    obtain ⟨a,ha⟩ := hg
    obtain ⟨c,hc⟩ := hs
    refine ⟨a+c,?_⟩
    filter_upwards [ha,hc] with t ht ht'
    dsimp only [R]
    rw [add_div]
    exact (abs_add_le _ _).trans (add_le_add ht ht')
  let f : Fin 3 → Ξ → NNReal → ℝ := fun i w t =>
    if i = 0 then G t w else if i = 1 then L t w else S t w
  have hf (i : Fin 3) : AEMeasurable (f i) Q := by
    fin_cases i
    · exact Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q G hGl
    · exact Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q L hLl
    · exact Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q S hSl
  have hIf : iIndepFun f Q := hI
  have hIR := hIf.indepFun_finsetSum_of_notMem₀ hf (s := ({0,2} : Finset (Fin 3)))
    (i := 1) (by decide)
  rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] at hIR
  refine ⟨Ξ,m,Q,pQ,R,L,hRm,hLl,hIR,hGI.add hSI,hRl,hRb,?_,?_⟩
  · let Z : NNReal → Ξ → ℝ := fun t w => G t w + L t w + S t w
    have hLaw : ∀ t : NNReal, P.map (X t) = Q.map (Z t) := by
      intro t
      have hz := Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q Z hTot
      have hm : AEMeasurable (Z t) Q := (measurable_pi_apply t).comp_aemeasurable hz
      letI : IsProbabilityMeasure (P.map (X t)) := Measure.isProbabilityMeasure_map (hX.1 t).aemeasurable
      letI : IsProbabilityMeasure (Q.map (Z t)) := Measure.isProbabilityMeasure_map hm
      apply Measure.ext_of_charFun
      funext ξ
      rw [hChar]
      simpa only [Z,neg_neg,hσ] using (hTc t ξ).symm
    refine (realNativeMarginalsDetermineWholeLawV3 P Q X Z hX hTot hLaw).trans ?_
    congr 1
    funext w t
    simp only [R,Z]
    ring
  · intro t ξ
    rw [show L t = Kyprianou.largeJumpProcess Q nu N t from funext (hL t)]
    exact (Kyprianou.largeJumpProcessLevy Q nu hπ0 N).2 t ξ

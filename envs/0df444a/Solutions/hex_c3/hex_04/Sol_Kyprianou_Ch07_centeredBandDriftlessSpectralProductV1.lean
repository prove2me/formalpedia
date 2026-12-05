-- Prove2me | solution 1 for Kyprianou.Ch07.centeredBandDriftlessSpectralProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T09:14:12.631714+00:00
-- url     : https://prove2.me/submissions/32db06f2-7cb4-4a10-bb86-315ad357091d

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_52.hex_47.Thm_Kyprianou_Ch06_compoundPoissonOpenUpperEntranceIsIrregularV1
import Theorems.hex_4e.hex_cd.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityUBV
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Theorems.hex_78.hex_b8.Thm_Kyprianou_Ch07_actualUnkilledBoundedDualLadderTripletsV1
import Theorems.hex_b0.hex_61.Thm_Kyprianou_Ch07_centeredUnitBandPureJumpFullyCompensatedExponentV1
import Theorems.hex_b2.hex_4d.Thm_Kyprianou_Ch07_integrableCenteredNoncompoundLevyUnboundedBothSidesV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1


open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

theorem completionTransportForFriendly
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (b : ℝ) (σ : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b σ Pi)
    (hInt : Integrable (X 1) P) :
    let Y := fun (t : NNReal) (w : NullMeasurableSpace Ω P) => X t w
    IsRealLevyProcess P.completion Y ∧ IsLevyKhintchineTriplet P.completion Y b σ Pi ∧
    Integrable (Y 1) P.completion ∧
    (∫ w, Y 1 w ∂P.completion) = ∫ w, X 1 w ∂P := by
  dsimp only
  let j : NullMeasurableSpace Ω P → Ω := fun w => w
  have hj : Measurable j := fun _ hs => hs.nullMeasurableSet
  have hjmap : Measure.map j P.completion = P := by
    ext s hs
    rw [Measure.map_apply hj hs]
    rfl
  have hmeas {f : Ω → ℝ} (hf : Measurable f) :
      Measurable (fun (w : NullMeasurableSpace Ω P) => f w) := hf.comp hj
  have hmap {f : Ω → ℝ} (hf : Measurable f) :
      Measure.map (fun (w : NullMeasurableSpace Ω P) => f w) P.completion =
      Measure.map f P := by
    change Measure.map (f ∘ j) P.completion = _
    rw [← Measure.map_map hf hj, hjmap]
  have h_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Ω → E} (hf : StronglyMeasurable f) :
      (∫ w : NullMeasurableSpace Ω P, f w ∂P.completion) = ∫ w, f w ∂P := by
    change (∫ w, f (j w) ∂P.completion) = _
    rw [← integral_map_of_stronglyMeasurable hj hf, hjmap]
  rcases hX with ⟨hm,h0,hs,hi,hcad⟩
  rcases hT with ⟨hPi0,hPi2,hPiInt,hChar⟩
  refine ⟨⟨fun t => hmeas (hm t), ?_, ?_, ?_, ?_⟩,
    ⟨hPi0,hPi2,hPiInt,?_⟩, ?_, h_integral (hm 1).stronglyMeasurable⟩
  · change ∀ᵐ w : Ω ∂P, X 0 w = 0
    exact h0
  · intro s t
    have hst : Measurable (fun w : Ω => X (s+t) w - X s w) := (hm (s+t)).sub (hm s)
    exact (hmap hst).trans ((hs s t).trans (hmap (hm t)).symm)
  · intro n times htimes A hA
    change P {w : Ω | ∀ i : Fin n, X (times i.succ) w - X (times i.castSucc) w ∈ A i} =
      ∏ i : Fin n, P {w : Ω | X (times i.succ) w - X (times i.castSucc) w ∈ A i}
    exact hi n times htimes A hA
  · change ∀ᵐ w : Ω ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u : NNReal => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ x : ℝ, Filter.Tendsto (fun u : NNReal => X u w)
        (nhdsWithin t (Iio t)) (nhds x))
    exact hcad
  · intro t θ
    rw [h_integral (show StronglyMeasurable (fun w => Complex.exp (Complex.I *
      (↑(θ * X t w) : ℂ))) from (show Measurable _ by fun_prop).stronglyMeasurable)]
    exact hChar t θ
  · have hi' : Integrable (X 1) (Measure.map j P.completion) := hjmap.symm ▸ hInt
    exact hi'.comp_aemeasurable hj.aemeasurable

theorem closedRegularAndNoncompoundOfPureJumpUBV
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b 0 Pi)
    (hUV : ¬ (∫⁻ x in {x : ℝ | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤) :
    IsRegularFor P X 0 (Ici 0) ∧ ¬ IsCompoundPoissonProcess P X := by
  have habs : {x : ℝ | |x| < 1} = Ioo (-1:ℝ) 1 := by
    ext x
    simp only [mem_setOf_eq,mem_Ioo]
    exact abs_lt
  have ho := WorkerA.positiveRegularityUBV P X hX b 0 Pi hT
    (fun h => hUV (habs.symm ▸ h.2))
  refine ⟨?_,fun hc => ?_⟩
  · have hSet : {w | firstEntranceTime X 0 (Ioi 0) w = 0} ⊆
        {w | firstEntranceTime X 0 (Ici 0) w = 0} := by
      intro w hw
      have hm : firstEntranceTime X 0 (Ici 0) w ≤ firstEntranceTime X 0 (Ioi 0) w := by
        unfold firstEntranceTime
        apply sInf_le_sInf
        apply Set.image_mono
        intro t ht
        exact ⟨ht.1, show 0 ≤ 0 + X t w from le_of_lt (show 0 < 0 + X t w from ht.2)⟩
      exact le_antisymm (hm.trans_eq hw) bot_le
    unfold IsRegularFor at ho ⊢
    apply le_antisymm
    · exact (measure_mono (subset_univ _)).trans_eq measure_univ
    ·
      calc
        1 = P {w | firstEntranceTime X 0 (Ioi 0) w = 0} := ho.symm
        _ ≤ P {w | firstEntranceTime X 0 (Ici 0) w = 0} := measure_mono hSet
  · have hi := compoundPoissonOpenUpperEntranceIsIrregularV1 P X hX hc
    unfold IsIrregularFor at hi
    unfold IsRegularFor at ho
    exact zero_ne_one (hi.symm.trans ho)

end Kyprianou.Ch07


open MeasureTheory Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

theorem _root_.solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b 0 Pi)
    (hUV : ¬ (∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂Pi) < ⊤)
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0)
    (hInt : Integrable (X 1) P) (hMean : (∫ w, X 1 w ∂P) = 0)
    (hNo : ¬ 0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) :
    ∃ (ν μ : Measure ℝ) (e : NNReal),
      ν (Iic 0) = 0 ∧ μ (Iic 0) = 0 ∧
      (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal z ∂ν) < ⊤ ∧
      (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal z ∂μ) < ⊤ ∧
      (∫⁻ z, ENNReal.ofReal (z^2) ∂Pi) < ⊤ ∧
      ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
        Integrable (fun z : ℝ => Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)) Pi ∧
        (∫ z in Ioi (0:ℝ), (1-Complex.exp (c*(z:ℂ))) ∂ν) *
          (((e:ℝ):ℂ)*c + ∫ z in Ioi (0:ℝ), (1-Complex.exp (-c*(z:ℂ))) ∂μ) =
          -(∫ z, (Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)) ∂Pi) := by
  let Q := P.completion
  let Y (t : NNReal) (w : NullMeasurableSpace Ω P) := X t w
  haveI : IsProbabilityMeasure Q := ⟨show P univ = 1 from measure_univ⟩
  obtain ⟨hY,hTY,hYInt,hYMean⟩ := completionTransportForFriendly P X b 0 Pi hX hT hInt
  rw [hMean] at hYMean
  have hNoY : ¬ 0 < creepingProbability Q Y (fun _ => (⊤ : WithTop NNReal)) 1 := by
    change ¬ 0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1
    exact hNo
  let Z (t : NNReal) (w : NullMeasurableSpace Ω P) := -Y t w
  let PiD := Pi.map (fun z : ℝ => -z)
  have hZ : IsRealLevyProcess Q Z := realLevyProcessNegation Q Y hY
  have hTZ : IsLevyKhintchineTriplet Q Z (-b) 0 PiD :=
    (realLevyTripletReflectedV1 Q Y b 0 Pi hTY).1
  have hUVD : ¬ (∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂PiD) < ⊤ := by
    have hs : MeasurableSet {z : ℝ | |z| < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    rw [← lintegral_indicator hs] at hUV ⊢
    have ha : Measurable (fun z : ℝ => ENNReal.ofReal |z|) := by fun_prop
    change ¬ (∫⁻ z, {z : ℝ | |z| < 1}.indicator (fun z => ENNReal.ofReal |z|) z
      ∂Pi.map (fun z : ℝ => -z)) < ⊤
    rw [lintegral_map (ha.indicator hs) measurable_neg]
    simpa only [Set.indicator, Set.mem_setOf_eq, abs_neg] using hUV
  obtain ⟨hU,hNC⟩ := closedRegularAndNoncompoundOfPureJumpUBV Q Y b Pi hY hTY hUV
  obtain ⟨hD,hND⟩ := closedRegularAndNoncompoundOfPureJumpUBV Q Z (-b) PiD hZ hTZ hUVD
  have hS : Pi (Ioi 1) = 0 := measure_mono_null (by intro x hx; simp only [mem_compl_iff,mem_Icc]; exact fun h => not_lt_of_ge h.2 hx) hSupp
  have hSD : PiD (Ioi 1) = 0 := by
    change (Pi.map (fun z : ℝ => -z)) (Ioi 1) = 0
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    apply measure_mono_null _ hSupp
    intro x hx
    change 1 < -x at hx
    exact fun h => by have hl := h.1; linarith
  obtain ⟨hUn,hUnD⟩ := integrableCenteredNoncompoundLevyUnboundedBothSidesV1 Q Y hY hNC hYInt hYMean
  obtain ⟨hPi2,hK⟩ := centeredUnitBandPureJumpFullyCompensatedExponentV1 Q Y b Pi hY hTY hSupp hYMean
  let ψ (θ : ℝ) := -(∫ z, (Complex.exp (Complex.I * (↑(θ*z):ℂ))-1-
    Complex.I * (↑(θ*z):ℂ)) ∂Pi)
  have hψ (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * ((θ*Y t w : ℝ) : ℂ)) ∂Q) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ) := by
    simpa only [ψ, mul_neg,neg_mul,neg_neg] using (hK θ).2 t
  obtain ⟨d,e,ν,μ,U,W,φ,χ,hν,hμ,mν,mμ,_,_,hC,hWH,_,_,_,_⟩ :=
    actualUnkilledBoundedDualLadderTripletsV1 Q Y ψ b (-b) 0 Pi PiD hY hNC hND
      hU hD hTY hTZ hS hSD hUn hUnD hψ
  have hd : d = 0 := le_antisymm (le_of_not_gt (fun hd => hNoY (hC.mpr hd))) hν.2.1
  refine ⟨ν,μ,e.toNNReal,hν.2.2.1,hμ.2.2.1,mν,mμ,hPi2,fun θ => ⟨?_,?_⟩⟩
  · have hphase (z : ℝ) : Complex.I * (↑(θ*z):ℂ) = ((θ:ℂ)*Complex.I)*(z:ℂ) := by
      push_cast
      ring
    simpa only [hphase] using (hK θ).1
  · have hphase (z : ℝ) : Complex.I * (↑(θ*z):ℂ) = ((θ:ℂ)*Complex.I)*(z:ℂ) := by
      push_cast
      ring
    have hc : Complex.I * (θ:ℂ) = (θ:ℂ)*Complex.I := mul_comm _ _
    have hn : -Complex.I * (θ:ℂ) = -((θ:ℂ)*Complex.I) := by rw [neg_mul,hc]
    have hh := hWH θ
    simp only [hd,Complex.ofReal_zero,zero_mul,zero_add,hn,hc,neg_neg,ψ,hphase] at hh
    rw [Real.coe_toNNReal _ hμ.2.1]
    exact hh

end Kyprianou.Ch07

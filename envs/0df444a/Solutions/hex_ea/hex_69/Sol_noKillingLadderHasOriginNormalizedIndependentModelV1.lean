-- Prove2me | solution 1 for noKillingLadderHasOriginNormalizedIndependentModelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:53:54.191318+00:00
-- url     : https://prove2.me/submissions/8c87b98e-1ef2-4838-b650-469ed092072c

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem originNormalizeSubordinatorAux
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : NNReal → Ω → NNReal × NNReal) (hY : IsBivariateSubordinator P Y) :
    let Z (t : NNReal) (w : Ω) := if t = 0 then (0,0) else Y t w
    IsBivariateSubordinator P Z ∧
      (∀ w : Ω, Z 0 w = (0,0)) ∧ (∀ᵐ w ∂P, ∀ t, Z t w = Y t w) := by
  dsimp only
  let Z (t : NNReal) (w : Ω) : NNReal × NNReal := if t = 0 then (0,0) else Y t w
  have he : ∀ᵐ w ∂P, ∀ t, Z t w = Y t w := by
    filter_upwards [hY.2.1] with w hw t
    by_cases ht : t = 0 <;> simp [Z,ht,hw]
  change IsBivariateSubordinator P Z ∧ (∀ w : Ω, Z 0 w = (0,0)) ∧ _
  refine ⟨?_,by intro w; simp [Z],he⟩
  obtain ⟨hm,h0,hmono,hstat,hi,hreg⟩ := hY
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t
    by_cases ht : t = 0 <;> simp [Z,ht,hm]
  · exact Eventually.of_forall fun w => by simp [Z]
  · filter_upwards [he,hmono] with w hw hm
    simpa only [hw] using hm
  · intro s t
    have ha : (fun w => Z (s+t) w-Z s w) =ᵐ[P] fun w => Y (s+t) w-Y s w :=
      he.mono fun w hw => by change Z (s+t) w-Z s w = Y (s+t) w-Y s w; rw [hw,hw]
    have hb : Z t =ᵐ[P] Y t := he.mono fun w hw => hw t
    rw [Measure.map_congr ha,Measure.map_congr hb,hstat s t]
  · intro n times htimes A hA
    have hd : {w | ∀ i : Fin n, Z (times i.succ) w-Z (times i.castSucc) w ∈ A i}
        =ᵐ[P] {w | ∀ i : Fin n, Y (times i.succ) w-Y (times i.castSucc) w ∈ A i} :=
      he.mono fun w hw => by
        change (∀ i : Fin n, Z (times i.succ) w-Z (times i.castSucc) w ∈ A i) =
          (∀ i : Fin n, Y (times i.succ) w-Y (times i.castSucc) w ∈ A i)
        simp only [hw]
    rw [measure_congr hd,hi n times htimes A hA]
    apply Finset.prod_congr rfl
    intro i _
    apply measure_congr
    filter_upwards [he] with w hw
    change (Y (times i.succ) w-Y (times i.castSucc) w ∈ A i) =
      (Z (times i.succ) w-Z (times i.castSucc) w ∈ A i)
    simp only [hw]
  · filter_upwards [he,hreg] with w hw hr
    have e : (fun t => Z t w) = (fun t => Y t w) := funext hw
    simpa only [e] using hr


/-- If every actual ladder label survives almost surely, the
origin-normalized process together with constant infinite life is
the genuine independent model of the exact raw stopped pair. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → WithTop NNReal) (Y : NNReal → Ω → NNReal × NNReal)
    (hInf : ∀ᵐ w ∂P, D w = ⊤) (hY : IsBivariateSubordinator P Y) :
    let Z (t : NNReal) (w : Ω) := if t=0 then (0,0) else Y t w
    let E : Ω → WithTop NNReal := fun _ => ⊤
    IsBivariateSubordinator P Z ∧ (∀ w, Z 0 w = (0,0)) ∧ Measurable E ∧
      (∀ t : NNReal, P {w | (t:WithTop NNReal) < E w} =
        ENNReal.ofReal (Real.exp (-(0:ℝ)*(t:ℝ)))) ∧
      IndepFun E (fun w t => Z t w) P ∧
      Measure.map (fun w => (D w,fun t : NNReal =>
        if (t:WithTop NNReal) < D w then
          (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤))) P =
      Measure.map (fun w => (E w,fun t : NNReal =>
        if (t:WithTop NNReal) < E w then
          (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal)) else (⊤,⊤))) P := by
  dsimp only
  let Z (t : NNReal) (w : Ω) := if t=0 then (0,0) else Y t w
  obtain ⟨hZ,h0,hEq⟩ := originNormalizeSubordinatorAux P Y hY
  refine ⟨hZ,h0,measurable_const,?_ ,?_ ,?_⟩
  · intro t
    have hh : {w : Ω | (t:WithTop NNReal) < ⊤} = univ := by
      ext w
      exact iff_of_true (WithTop.coe_lt_top t) trivial
    rw [hh,measure_univ]
    simp
  · exact indepFun_const_left (⊤ : WithTop NNReal) (fun w t => Z t w)
  · apply Measure.map_congr
    filter_upwards [hInf,hEq] with w hw he
    simp only [hw,WithTop.coe_lt_top,if_true,he]

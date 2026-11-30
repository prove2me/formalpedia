-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.exponentialClockJointCharacteristicV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:52:50.734229+00:00
-- url     : https://prove2.me/submissions/fb3dcb19-aab5-4cd2-84bc-cbd0b7f92677

import Theorems.hex_ef.hex_be.Thm_Kyprianou_Ch06_Bridges_independentClockSampledCharacteristicV2
import Theorems.hex_21.hex_97.Thm_Kyprianou_Ch06_Bridges_realLevyIndependentClockLeftContinuousV2
import Theorems.hex_33.hex_20.Thm_Kyprianou_Ch06_Bridges_strictGridHorizonLimitV2
import Theorems.hex_3f.hex_05.Thm_Kyprianou_Ch06_exponentialClockRealMeasureLaw
import Theorems.hex_29.hex_41.Thm_Kyprianou_Ch06_exponentialClockComplexLaplaceTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Joint characteristic transform of a real Lévy process and its
independent exponential observation time. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e) (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (v theta : Real) (psi : Complex)
    (hPsi : ∀ t : NNReal, (∫ w, Complex.exp
      (Complex.I * (↑(theta * X t w) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * psi)) :
    (∫ w, Complex.exp (Complex.I *
      (↑(v * (e w : Real) + theta * X (e w) w) : Complex)) ∂P) =
    (p : Complex) / ((p : Complex) - Complex.I * (v : Complex) + psi) := by
  let phi (x : Real) := Complex.exp (Complex.I * (x : Complex))
  have hphi : Continuous phi := by fun_prop
  have hnorm (x : Real) : ‖phi x‖ = 1 := by
    simp [phi,Complex.norm_exp,Complex.mul_re]
  have hpsi (t : NNReal) : ‖Complex.exp (-(↑(t : Real) : Complex) * psi)‖ ≤ 1 := by
    rw [← hPsi t]
    have hb := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun w => phi (theta*X t w)) (C := 1)
      (Eventually.of_forall fun w => (hnorm _).le)
    change ‖∫ w, phi (theta*X t w) ∂P‖ ≤ 1
    simpa using hb
  have hRe : 0 ≤ psi.re := by
    have h := hpsi 1
    rw [Complex.norm_exp] at h
    have h' := Real.exp_le_one_iff.mp h
    simpa [Complex.mul_re] using h'
  have hpos : ∀ᵐ w ∂P, 0 < e w := by
    have hm : MeasurableSet {w | 0 < e w} := measurableSet_lt measurable_const he
    have hmass : P {w | 0 < e w} = 1 := by simpa using hExp 0
    rw [ae_iff]
    change P ({w | 0 < e w}ᶜ) = 0
    rw [measure_compl hm (measure_ne_top _ _),measure_univ,hmass,tsub_self]
  have hl := Bridges.realLevyIndependentClockLeftContinuousV2 P X hX e he hpos hind
  let d (n : Nat) : NNReal := 1 / ((n+1 : Nat) : NNReal)
  have hd (n : Nat) : 0 < d n := by dsimp [d]; positivity
  have hdl : Tendsto d atTop (𝓝 0) := by
    simpa [d] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
  let k (n : Nat) (t : NNReal) := Nat.ceil ((t : Real)/(d n : Real))-1
  let s (n j : Nat) := (j : NNReal)*d n
  have hk (n : Nat) : Measurable (k n) :=
    (measurable_of_countable (fun j : Nat => j-1)).comp
      (Nat.measurable_ceil.comp (measurable_id.coe_nnreal_real.div_const _))
  let F (n : Nat) (w : Omega) := phi (v*(e w : Real)) *
    phi (theta*X (s n (k n (e w))) w)
  let G (n : Nat) (w : Omega) := phi (v*(e w : Real)) *
    Complex.exp (-(↑(s n (k n (e w)) : Real) : Complex) * psi)
  let f (w : Omega) := phi (v*(e w : Real))*phi (theta*X (e w) w)
  let g (w : Omega) := phi (v*(e w : Real)) *
    Complex.exp (-(↑(e w : Real) : Complex)*psi)
  have hm (n : Nat) : Measurable (fun w => X (s n (k n (e w))) w) := by
    intro A hA
    have hset : {w | X (s n (k n (e w))) w ∈ A} =
        ⋃ j : Nat, {w | k n (e w) = j} ∩ {w | X (s n j) w ∈ A} := by
      ext w
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨k n (e w),rfl,h⟩,fun ⟨j,hj,h⟩ => hj ▸ h⟩
    change MeasurableSet {w | X (s n (k n (e w))) w ∈ A}
    rw [hset]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun ((hk n).comp he) measurable_const).inter (hX.1 _ hA)
  have hF (n : Nat) : Measurable (F n) :=
    (hphi.measurable.comp (measurable_const.mul he.coe_nnreal_real)).mul
      (hphi.measurable.comp (measurable_const.mul (hm n)))
  have hG (n : Nat) : Measurable (G n) :=
    (hphi.measurable.comp (measurable_const.mul he.coe_nnreal_real)).mul
      ((measurable_of_countable (fun j : Nat =>
        Complex.exp (-(↑(s n j : Real) : Complex)*psi))).comp ((hk n).comp he))
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (f w)) ∧
      Tendsto (fun n => G n w) atTop (𝓝 (g w)) := by
    filter_upwards [hpos,hl] with w hw hwc
    have ht := (Bridges.strictGridHorizonLimitV2 d hd hdl (e w) hw).2
    have hx := hwc.tendsto.comp ht
    have htime := NNReal.continuous_coe.continuousAt.tendsto.comp
      (ht.mono_right nhdsWithin_le_nhds)
    refine ⟨tendsto_const_nhds.mul
      (hphi.continuousAt.tendsto.comp (tendsto_const_nhds.mul hx)),?_⟩
    have hce : Continuous (fun t : Real => Complex.exp (-(t : Complex)*psi)) := by fun_prop
    exact tendsto_const_nhds.mul (hce.continuousAt.tendsto.comp htime)
  have hFlim := tendsto_integral_of_dominated_convergence (fun _ : Omega => (1 : Real))
    (fun n => (hF n).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall fun w => by simp [F,norm_mul,hnorm])
    (hlim.mono fun _ h => h.1)
  have hGlim := tendsto_integral_of_dominated_convergence (fun _ : Omega => (1 : Real))
    (fun n => (hG n).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall fun w => by
      simpa [G,norm_mul,hnorm] using hpsi (s n (k n (e w))))
    (hlim.mono fun _ h => h.2)
  have hEq (n : Nat) : (∫ w, F n w ∂P) = ∫ w, G n w ∂P :=
    Bridges.independentClockSampledCharacteristicV2 P X e hX.1 he hind
      (k n) (hk n) (s n) v theta psi hPsi
  have hInt : (∫ w, f w ∂P) = ∫ w, g w ∂P := by
    have hfun : (fun n => ∫ w, F n w ∂P) = fun n => ∫ w, G n w ∂P := funext hEq
    rw [hfun] at hFlim
    exact tendsto_nhds_unique hFlim hGlim
  let z := psi - Complex.I*(v : Complex)
  have hz : 0 ≤ z.re := by simpa [z,Complex.mul_re] using hRe
  let j (t : Real) := Complex.exp (-z*(t : Complex))
  have hj : Measurable j := by fun_prop
  have hLaw := exponentialClockRealMeasureLaw P e he p hp hExp
  calc
    _ = ∫ w, f w ∂P := by
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp [f,phi]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = ∫ w, g w ∂P := hInt
    _ = ∫ w, j (e w : Real) ∂P := by
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp [g,j,z,phi]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = ∫ t, j t ∂expMeasure p := by
      rw [← hLaw,integral_map he.coe_nnreal_real.aemeasurable hj.aestronglyMeasurable]
    _ = _ := by
      rw [exponentialClockComplexLaplaceTransform p hp z hz]
      congr 1
      dsimp [z]
      ring

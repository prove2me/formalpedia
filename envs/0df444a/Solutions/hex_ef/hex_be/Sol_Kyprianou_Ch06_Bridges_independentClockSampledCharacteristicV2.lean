-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.independentClockSampledCharacteristicV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:24:10.47688+00:00
-- url     : https://prove2.me/submissions/f8e4fa9a-9542-4a40-a0b5-7f75404f6816

import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Conditional characteristic integration for a countably valued time
chosen from an independent clock. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e : Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (he : Measurable e)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (k : NNReal → Nat) (hk : Measurable k) (s : Nat → NNReal)
    (v theta : Real) (psi : Complex)
    (hPsi : ∀ t : NNReal, (∫ w, Complex.exp
      (Complex.I * (↑(theta * X t w) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * psi)) :
    (∫ w, Complex.exp (Complex.I * (↑(v * (e w : Real)) : Complex)) *
      Complex.exp (Complex.I * (↑(theta * X (s (k (e w))) w) : Complex)) ∂P) =
    ∫ w, Complex.exp (Complex.I * (↑(v * (e w : Real)) : Complex)) *
      Complex.exp (-(↑(s (k (e w)) : Real) : Complex) * psi) ∂P := by
  let path (w : Omega) (t : NNReal) := X t w
  have hp : Measurable path := measurable_pi_lambda _ hX
  have hi := Bridges.finiteCylindersImplyPathIndependence P X e hX he hind
  have hj := hi.map_prod_eq_prod_map_map he.aemeasurable hp.aemeasurable
  let mu := P.map e
  let nu := P.map path
  haveI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map he.aemeasurable
  haveI : IsProbabilityMeasure nu := Measure.isProbabilityMeasure_map hp.aemeasurable
  let Z := NNReal × (NNReal → Real)
  let U (z : Z) := z.2 (s (k z.1))
  have hU : Measurable U := by
    intro A hA
    have hset : {z : Z | U z ∈ A} =
        ⋃ j : Nat, {z : Z | k z.1 = j} ∩ {z : Z | z.2 (s j) ∈ A} := by
      ext z
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,U]
      exact ⟨fun h => ⟨k z.1,rfl,h⟩,fun ⟨j,hj,h⟩ => hj ▸ h⟩
    change MeasurableSet {z : Z | U z ∈ A}
    rw [hset]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun (hk.comp measurable_fst) measurable_const).inter
        (((measurable_pi_apply (s j)).comp measurable_snd) hA)
  let phi (x : Real) := Complex.exp (Complex.I * (x : Complex))
  have hphi : Measurable phi := by fun_prop
  have hn (x : Real) : ‖phi x‖ = 1 := by
    simp [phi,Complex.norm_exp,Complex.mul_re]
  let f (z : Z) := phi (v*(z.1 : Real)) * phi (theta*U z)
  have hf : Measurable f :=
    (hphi.comp (measurable_const.mul measurable_fst.coe_nnreal_real)).mul
      (hphi.comp (measurable_const.mul hU))
  have hfi : Integrable f (mu.prod nu) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by simp [f,norm_mul,hn])
  let g (t : NNReal) := phi (v*(t : Real)) *
    Complex.exp (-(↑(s (k t) : Real) : Complex) * psi)
  have hg : Measurable g :=
    (hphi.comp (measurable_const.mul measurable_id.coe_nnreal_real)).mul
      ((measurable_of_countable (fun j : Nat =>
        Complex.exp (-(↑(s j : Real) : Complex) * psi))).comp hk)
  have hsection (t : NNReal) : (∫ y, f (t,y) ∂nu) = g t := by
    have hm : Measurable (fun y : NNReal → Real => f (t,y)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hp.aemeasurable hm.aestronglyMeasurable]
    change (∫ w, phi (v*(t : Real))*phi (theta*X (s (k t)) w) ∂P) = g t
    rw [integral_const_mul]
    exact congrArg (fun z => phi (v*(t : Real))*z) (hPsi (s (k t)))
  calc
    _ = ∫ z, f z ∂P.map (fun w => (e w,path w)) :=
      (integral_map (he.prodMk hp).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ z, f z ∂(mu.prod nu) := by rw [hj]
    _ = ∫ t, ∫ y, f (t,y) ∂nu ∂mu := integral_prod f hfi
    _ = ∫ t, g t ∂mu := by congr 1; funext t; exact hsection t
    _ = _ := integral_map he.aemeasurable hg.aestronglyMeasurable

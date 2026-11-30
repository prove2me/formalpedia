-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteVariationJointJumpExponentInjectiveV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:02:36.479865+00:00
-- url     : https://prove2.me/submissions/64b73deb-91f5-4228-91e7-58542fd2759a

import Theorems.hex_b5.hex_04.Thm_Kyprianou_Ch06_Bridges_finiteVariationJointExponentUnwrapV2
import Theorems.hex_7c.hex_13.Thm_Kyprianou_Ch06_Bridges_jointCosineWeightedJumpMeasureEqualityV2
import Theorems.hex_f2.hex_c5.Thm_Kyprianou_Ch06_Bridges_countableFiniteWeightMeasureDeterminationV2
import Theorems.hex_a5.hex_91.Thm_Kyprianou_Ch06_Bridges_cosineReciprocalFrequencySeparatesZeroV2
import Mathlib.Tactic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution (M N : Measure (NNReal × Real))
    (hM0 : M {(0,0)} = 0) (hN0 : N {(0,0)} = 0)
    (hM : Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) M)
    (hN : Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) N)
    (hMi : ∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) M)
    (hNi : ∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) N)
    (heq : ∀ v t : Real,
      Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂M) =
        Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂N)) :
    M = N := by
  have h := Kyprianou.Ch06.Bridges.finiteVariationJointExponentUnwrapV2 M N hM hN heq
  let q (n : Nat) : Real := 1/((n : Real)+1)
  let a (n : Nat) : Real := if n % 2 = 0 then q (n/2) else 0
  let b (n : Nat) : Real := if n % 2 = 0 then 0 else q (n/2)
  let w (n : Nat) (z : NNReal × Real) : ENNReal :=
    ENNReal.ofReal (2-2*Real.cos (a n*(z.1 : Real)+b n*z.2))
  have hzero : {z | ∀ n, w n z = 0} ⊆ ({(0,0)} : Set (NNReal × Real)) := by
    intro z hz
    have hf (n : Nat) : Real.cos (q n*(z.1 : Real)) = 1 := by
      have hh := hz (2*n)
      have hmod : (2*n)%2 = 0 := by omega
      have hdiv : (2*n)/2 = n := by omega
      simp only [w,a,b,hmod,hdiv,if_true,zero_mul,add_zero,
        ENNReal.ofReal_eq_zero] at hh
      linarith [Real.cos_le_one (q n*(z.1 : Real))]
    have hs (n : Nat) : Real.cos (q n*z.2) = 1 := by
      have hh := hz (2*n+1)
      have hmod : (2*n+1)%2 ≠ 0 := by omega
      have hdiv : (2*n+1)/2 = n := by omega
      simp only [w,a,b,hmod,hdiv,if_false,zero_mul,zero_add,
        ENNReal.ofReal_eq_zero] at hh
      linarith [Real.cos_le_one (q n*z.2)]
    have h1 := Kyprianou.Ch06.Bridges.cosineReciprocalFrequencySeparatesZeroV2 _ hf
    have h2 := Kyprianou.Ch06.Bridges.cosineReciprocalFrequencySeparatesZeroV2 _ hs
    apply Set.mem_singleton_iff.mpr
    apply Prod.ext
    · exact NNReal.coe_injective (by simpa using h1)
    · exact h2
  apply Kyprianou.Ch06.Bridges.countableFiniteWeightMeasureDeterminationV2 M N w
  · intro n
    unfold w
    fun_prop
  · intro n z
    exact ENNReal.ofReal_ne_top
  · exact measure_mono_null hzero hM0
  · exact measure_mono_null hzero hN0
  · intro n
    exact Kyprianou.Ch06.Bridges.jointCosineWeightedJumpMeasureEqualityV2
      M N hMi hNi h (a n) (b n)

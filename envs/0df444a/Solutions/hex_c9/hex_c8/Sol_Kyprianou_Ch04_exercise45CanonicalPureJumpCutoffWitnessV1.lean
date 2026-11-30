-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45CanonicalPureJumpCutoffWitnessV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:04:45.021333+00:00
-- url     : https://prove2.me/submissions/a697afff-5532-4d3a-aca4-acea75f4d105

import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_82.hex_8b.Thm_Kyprianou_Ch04_exercise45KLSCanonicalUniformDriverV1
import Theorems.hex_43.hex_6a.Thm_Kyprianou_Ch04_exercise45KLSCanonicalPhysicalWindowEqV1
import Theorems.hex_bf.hex_19.Thm_Kyprianou_Ch04_exercise45KLSCanonicalStrictCutoffSourceLimitV1
import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

open Function

open Kyprianou.Ch04
theorem solution
    (triplet : LevyKhintchineTriple) (hNoGaussian : triplet.gaussianVariance = 0)
    (T : NNReal) :
    ∃ (Λ : Type) (m : MeasurableSpace Λ),
      letI : MeasurableSpace Λ := m
      ∃ (Q : Measure Λ) (Z L : NNReal → Λ → ℝ) (e : ℕ → ℝ),
        IsProbabilityMeasure Q ∧ IsLevyProcess Z Q ∧
        (∀ t : NNReal, ∀ ξ : ℝ, charFun (Q.map (Z t)) ξ =
          Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent triplet ξ)) ∧
        (∀ n, 0 < e n) ∧ Tendsto e atTop (nhdsWithin (0 : ℝ) (Ioi 0)) ∧
        (∀ᵐ w ∂Q, ∀ t : NNReal, 0 < t →
          Tendsto (fun u => Z u w) (nhdsWithin t (Iio t)) (nhds (L t w))) ∧
        (∀ᵐ w ∂Q,
          let μ := Kyprianou.Ch04.pathJumpMeasure Z L w
          IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}) μ ∧
          (∀ n, IntegrableOn Prod.snd
            (Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | e n < |x| ∧ |x| < 1}) μ) ∧
          Tendsto (fun n => triplet.drift * (T : ℝ) +
            (∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}, z.2 ∂μ) +
            (∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | e n < |x| ∧ |x| < 1}, z.2 ∂μ) -
            (T : ℝ) * ∫ x in {x : ℝ | e n < |x| ∧ |x| < 1}, x ∂triplet.levyMeasure)
            atTop (nhds (Z T w))) := by
  classical
  obtain ⟨b,σ,ν,hν⟩ := triplet
  change σ = 0 at hNoGaussian
  subst σ
  haveI := hν.sigmaFinite
  obtain ⟨Ω,m,P,hP,N,Z,e,hZ,hChar,he,he0,hU⟩ :=
    exercise45KLSCanonicalUniformDriverV1 b ν hν T
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hP
  let L : NNReal → Ω → ℝ := fun t w => leftLim (fun u => Z u w) t
  obtain ⟨r,hr,hr0,hLimit⟩ :=
    exercise45KLSCanonicalStrictCutoffSourceLimitV1 P ν hν N b T Z hZ e he he0 hU
  have hPhysical := exercise45KLSCanonicalPhysicalWindowEqV1 P ν hν N b T Z hZ e he he0 hU
  refine ⟨Ω,m,P,Z,L,r,hP,hZ,hChar,hr,hr0,?_,?_⟩
  · filter_upwards [hZ.cadlag_ae] with w hw
    intro t ht
    obtain ⟨l,hl⟩ := (hw t).2
    haveI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [show L t w = l from leftLim_eq_of_tendsto hl]
    exact hl
  · filter_upwards [hLimit,hPhysical] with w hlim hphys
    let B : Set ℝ := {x | 1 ≤ |x|}
    let C (n : ℕ) : Set ℝ := {x | r n < |x| ∧ |x| < 1}
    have hB : MeasurableSet B := measurableSet_le measurable_const continuous_abs.measurable
    have hC (n : ℕ) : MeasurableSet (C n) :=
      (measurableSet_lt measurable_const continuous_abs.measurable).inter
        (measurableSet_lt continuous_abs.measurable measurable_const)
    obtain ⟨hB',hBI⟩ := hphys B hB ⟨1/2,by norm_num,fun x hx => by
      change 1 ≤ |x| at hx
      exact lt_of_lt_of_le (by norm_num) hx⟩
    have hC' (n : ℕ) := hphys (C n) (hC n) ⟨r n,hr n,fun _ hx => hx.1⟩
    refine ⟨hBI,fun n => (hC' n).2,?_⟩
    apply hlim.congr
    intro n
    rw [hB',(hC' n).1]

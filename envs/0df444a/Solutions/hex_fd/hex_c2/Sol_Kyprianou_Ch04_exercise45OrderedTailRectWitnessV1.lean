-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45OrderedTailRectWitnessV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:58:27.668881+00:00
-- url     : https://prove2.me/submissions/ad77fa42-39ae-4567-9e2d-a196a01f3763

import Theorems.hex_2b.hex_02.Thm_Kyprianou_Ch04_finiteTailBandDataV1
import Theorems.hex_b8.hex_82.Thm_Kyprianou_Ch04_finiteBandSharedSampledMartingalesV1
import Theorems.hex_d8.hex_71.Thm_Kyprianou_Ch04_finiteBandNestedMarkMartingaleV1
import Theorems.hex_be.hex_96.Thm_Kyprianou_Ch04_finiteTailBandTerminalEnergyV1
import Theorems.hex_ae.hex_11.Thm_Kyprianou_Ch04_exercise45PoissonCutoffDifferenceV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Assemble the compensated band martingales on the sorted grids. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal)
      (r : ℕ → ℝ) (s : ℕ → NNReal) (k l : ℕ),
      (∀ i, 0 < r i ∧ r i < b) → Antitone r → (∀ j, s j ≤ T) → Monotone s →
      ∃ (F G : Filtration ℕ inferInstance) (M : ℕ → ℕ → Ω → ℝ),
        (∀ i ≤ k, Martingale (M i) F P) ∧
        Martingale (fun i => M i l) G P ∧
        (∀ᵐ w ∂P, ∀ i ≤ k, ∀ j ≤ l, A (r i) (s j) w-A b (s j) w = M i j w) ∧
        (∫⁻ w, (‖M k l w‖₊ : ENNReal)^2 ∂P) ≤
          ENNReal.ofReal ((T : ℝ) *
            (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal) := by
  intro A b hb hb1 T r s k l hr hanti hs hmono
  let B (i : ℕ) : Set ℝ := {x | r i < |x| ∧ |x| ≤ b}
  have hd (i : ℕ) := Kyprianou.Ch04.finiteTailBandDataV1 ν hν (r i) b (hr i).1 hb1
  have hm : Monotone B := by
    intro i j hij x hx
    exact ⟨(hanti hij).trans_lt hx.1,hx.2⟩
  let M (i j : ℕ) (w : Ω) := (∫ z in Ioc (0:ℝ) (s j:ℝ) ×ˢ B i, z.2 ∂(N.N w)) -
    (s j:ℝ)*∫ x in B i, x ∂ν
  obtain ⟨F,hF⟩ := Kyprianou.Ch04.finiteBandSharedSampledMartingalesV1
    P ν N B (fun i => (hd i).1) (fun i => (hd i).2.1)
    (fun i => (hd i).2.2.1) s hmono
  obtain ⟨G,hG⟩ := Kyprianou.Ch04.finiteBandNestedMarkMartingaleV1
    P ν N B (fun i => (hd i).1) (fun i => (hd i).2.1)
    (fun i => (hd i).2.2.1) hm (s l)
  have he := Kyprianou.Ch04.finiteTailBandTerminalEnergyV1
    P ν hν N (r k) b (hr k).1 hb1 (s l) T (hs l)
  refine ⟨F,G,M,fun i _ => hF i,hG,?_,he⟩
  have hrep := ae_all_iff.mpr (fun i : ℕ =>
    Kyprianou.Ch04.exercise45PoissonCutoffDifferenceV1 P ν hν N hZero
      (r i) b (hr i).1 (hr i).2 hb1)
  filter_upwards [hrep] with w hw
  intro i hi j hj
  exact hw i (s j)

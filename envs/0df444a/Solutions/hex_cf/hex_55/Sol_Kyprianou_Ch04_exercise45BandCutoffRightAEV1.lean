-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45BandCutoffRightAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:27:05.605087+00:00
-- url     : https://prove2.me/submissions/6d7ca655-b16f-43f4-b8a7-68b8c7f9cbf5

import Theorems.hex_30.hex_b7.Thm_Kyprianou_Ch04_localThresholdIntegralRightV1
import Theorems.hex_da.hex_81.Thm_Kyprianou_Ch04_closedTimeBandIntensityFinite
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Apply local threshold continuity simultaneously on countably many lower bands. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ T : NNReal, ∀ᵐ w ∂P, ∀ a : ℝ, 0 < a → a < 1 → ∀ t ≤ T,
      ContinuousWithinAt (fun e => A e t w) (Ici a) a := by
  intro A T
  let c (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let B (n : ℕ) : Set ℝ := {x | c n < |x| ∧ |x| < 1}
  have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hm (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_lt measurable_const measurable_id.abs).inter
      (measurableSet_lt measurable_id.abs measurable_const)
  have hf (n : ℕ) : ν (B n) < ⊤ :=
    (measure_mono (show B n ⊆ {z | c n ≤ |z|} from fun z hz => hz.1.le)).trans_lt
      (hν.measure_setOf_abs_ge_lt_top (hc n))
  have hN (n : ℕ) : ∀ᵐ w ∂P, N.N w (Icc (0:ℝ) (T:ℝ) ×ˢ B n) < ⊤ := by
    filter_upwards [N.integer_valued (measurableSet_Icc.prod (hm n))
      (Kyprianou.Ch04.closedTimeBandIntensityFinite ν T (B n) (hf n))] with w hw
    obtain ⟨k,hk⟩ := hw
    rw [hk]
    exact ENNReal.natCast_lt_top k
  filter_upwards [ae_all_iff.mpr hN] with w hw
  intro a ha ha1 t ht
  have hlim : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := (hlim.eventually (Iio_mem_nhds ha)).exists
  let D : Set (ℝ × ℝ) := Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | |x| < 1}
  let E : Set ℝ := {x | |x| < 1}
  have hD : MeasurableSet D := measurableSet_Icc.prod
    (measurableSet_lt measurable_id.abs measurable_const)
  have hE : MeasurableSet E := measurableSet_lt measurable_id.abs measurable_const
  have hDfin : N.N w (D ∩ {z | c n < |z.2|}) < ⊤ :=
    (measure_mono (show D ∩ {z | c n < |z.2|} ⊆ Icc (0:ℝ) (T:ℝ) ×ˢ B n from
      fun z hz => ⟨⟨hz.1.1.1,hz.1.1.2.trans (by exact_mod_cast ht)⟩,hz.2,hz.1.2⟩)).trans_lt (hw n)
  have hEfin : ν (E ∩ {z | c n < |z|}) < ⊤ :=
    (measure_mono (show E ∩ {z | c n < |z|} ⊆ B n from fun z hz => ⟨hz.2,hz.1⟩)).trans_lt (hf n)
  have h1 := Kyprianou.Ch04.localThresholdIntegralRightV1 (N.N w) D hD
    (fun z => |z.2|) Prod.snd measurable_snd.abs measurable_snd (c n) a 1 hn hDfin
    (fun z hz => by simpa [Real.norm_eq_abs] using hz.2.le)
  have h2 := Kyprianou.Ch04.localThresholdIntegralRightV1 ν E hE
    (fun z => |z|) id measurable_id.abs measurable_id (c n) a 1 hn hEfin
    (fun z hz => by simpa [Real.norm_eq_abs] using hz.le)
  have hR (r : ℝ) : D ∩ {z | r < |z.2|} =
      Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | r < |x| ∧ |x| < 1} := by
    ext z
    exact ⟨fun hz => ⟨hz.1.1,hz.2,hz.1.2⟩,fun hz => ⟨⟨hz.1,hz.2.2⟩,hz.2.1⟩⟩
  have hS (r : ℝ) : E ∩ {z | r < |z|} = {z : ℝ | r < |z| ∧ |z| < 1} := by
    ext z
    exact and_comm
  have h := h1.sub (continuousWithinAt_const.mul h2 :
    ContinuousWithinAt (fun r => (t:ℝ)*(∫ z in E ∩ {z | r < |z|}, z ∂ν)) (Ici a) a)
  have he : (fun e => A e t w) =
      (fun r => ∫ z in D ∩ {z | r < |z.2|}, z.2 ∂(N.N w)) -
      (fun r => (t:ℝ)*(∫ z in E ∩ {z | r < |z|}, z ∂ν)) := by
    funext r
    change A r t w = (∫ z in D ∩ {z | r < |z.2|}, z.2 ∂(N.N w)) -
      (t:ℝ)*(∫ z in E ∩ {z | r < |z|}, z ∂ν)
    rw [hR,hS]
  rw [he]
  exact h

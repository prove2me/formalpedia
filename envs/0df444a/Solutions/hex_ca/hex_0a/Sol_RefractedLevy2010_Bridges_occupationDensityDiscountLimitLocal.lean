-- Prove2me | solution 1 for RefractedLevy2010.Bridges.occupationDensityDiscountLimitLocal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:27:07.312156+00:00
-- url     : https://prove2.me/submissions/3e40ac65-7ae6-493b-9b26-b7f8b32463b6

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (Tn : ℕ → Ω → ℝ≥0∞) (q : ℝ) (qn : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (hF : ∀ n, HasDensity P U (qn n) (Tn n) (F n))
    (hL : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hB : ∀ l u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u, F n y ≤ C)
    (hOL : ∀ B : Set ℝ, MeasurableSet B →
      Tendsto (fun n => occupation P U (qn n) (Tn n) B) atTop (𝓝 (occupation P U q T B))) :
    HasDensity P U q T f := by
  have hfm := measurable_of_tendsto_metrizable (fun n => (hF n).1) (tendsto_pi_nhds.mpr hL)
  have hAll : ∀ᵐ y ∂volume, ∀ n, 0 ≤ F n y := ae_all_iff.2 (fun n => (hF n).2.1)
  have hN : ∀ᵐ y ∂volume, 0 ≤ f y := hAll.mono fun y hy => ge_of_tendsto' (hL y) hy
  let ν := volume.restrict (Ioi (0 : ℝ))
  let A (z : Ω × ℝ) := U z.2.toNNReal z.1
  let G (z : Ω × ℝ) := if ENNReal.ofReal z.2 < T z.1 then ENNReal.ofReal (Real.exp (-q*z.2)) else 0
  have hA : Measurable A :=
    hU.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hG : Measurable G := (((measurable_const.mul measurable_snd).exp).ennreal_ofReal).ite
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hT.comp measurable_fst)) measurable_const
  let μ := ((P.prod ν).withDensity G).map A
  let νdensity := volume.withDensity (ENNReal.ofReal ∘ f)
  have hμ (B : Set ℝ) (hB' : MeasurableSet B) : μ B = occupation P U q T B := by
    rw [show μ = ((P.prod ν).withDensity G).map A from rfl,Measure.map_apply hA hB',
      withDensity_apply _ (hB'.preimage hA),← lintegral_indicator (hB'.preimage hA)]
    rw [lintegral_prod _ (hG.indicator (hB'.preimage hA)).aemeasurable]
    unfold occupation
    apply lintegral_congr
    intro ω
    apply lintegral_congr
    intro t
    by_cases hb : U t.toNNReal ω ∈ B <;> by_cases ht : ENNReal.ofReal t < T ω <;>
      simp [A,G,hb,ht,indicator]
  have hdens (B : Set ℝ) (hB' : MeasurableSet B) : νdensity B = ∫⁻ y in B,ENNReal.ofReal (f y) :=
    withDensity_apply _ hB'
  have hf (B : Set ℝ) (hB' : MeasurableSet B) (l u : ℝ) (hBK : B ⊆ Icc l u) : μ B = νdensity B := by
    have hBF : volume B < ⊤ := (measure_mono hBK).trans_lt measure_Icc_lt_top
    rw [hμ B hB',hdens B hB']
    have hT := hOL B hB'
    simp_rw [fun n => (hF n).2.2 B hB'] at hT
    obtain ⟨C,_,hC⟩ := hB l u
    have hDom : Tendsto (fun n => ∫⁻ y in B,ENNReal.ofReal (F n y)) atTop
        (𝓝 (∫⁻ y in B,ENNReal.ofReal (f y))) := by
      apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal C)
      · exact Eventually.of_forall fun n => (hF n).1.ennreal_ofReal
      · filter_upwards [hC] with n hn
        filter_upwards [ae_restrict_mem hB' (μ := volume)] with y hy
        exact ENNReal.ofReal_le_ofReal (hn y (hBK hy))
      · rw [lintegral_const,Measure.restrict_apply_univ]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBF).ne
      · exact Eventually.of_forall fun y => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL y)
    exact tendsto_nhds_unique hT hDom
  refine ⟨hfm,hN,?_⟩
  intro B hB'
  let Bn (n : ℕ) := B ∩ Icc (-(n : ℝ)) (n : ℝ)
  have hBm : Monotone Bn := by
    intro i j hij
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact inter_subset_inter_right B (Icc_subset_Icc (neg_le_neg h) h)
  have hBmn (n : ℕ) : MeasurableSet (Bn n) := hB'.inter measurableSet_Icc
  have hUnion : (⋃ n, Bn n) = B := by
    ext y
    constructor
    · intro H; obtain ⟨n,hn⟩ := mem_iUnion.mp H; exact hn.1
    · intro hy
      obtain ⟨n,hn⟩ := exists_nat_ge |y|
      exact mem_iUnion.mpr ⟨n,hy,((neg_le_neg hn).trans (neg_abs_le y)), (le_abs_self y).trans hn⟩
  have h₀ := tendsto_measure_iUnion_atTop (μ := μ) hBm
  have h₁ := tendsto_measure_iUnion_atTop (μ := νdensity) hBm
  rw [hUnion] at h₀ h₁
  have he (n : ℕ) : μ (Bn n) = νdensity (Bn n) :=
    hf _ (hBmn n) _ _ inter_subset_right
  rw [← hμ B hB',← hdens B hB']
  exact tendsto_nhds_unique h₀ (h₁.congr (fun n => (he n).symm))

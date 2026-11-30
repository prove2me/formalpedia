-- Prove2me | solution 1 for FoundationsRL.EluderUCB.lemma_10_structured
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:31:21.787999+00:00
-- url     : https://prove2.me/submissions/e206f7eb-e5dd-42a6-9429-7391c891c9c2

import Mathlib
import Definitions.hex_ca.hex_f4.Def_FoundationsRL_EluderUCB_meanReward
import Definitions.hex_6d.hex_1f.Def_FoundationsRL_EluderUCB_IsStructuredBanditProcess
import Definitions.hex_08.hex_f1.Def_FoundationsRL_EluderUCB_IsEmpiricalMinimizer
import Definitions.hex_19.hex_92.Def_FoundationsRL_EluderUCB_confidenceSet
import Theorems.hex_dd.hex_d0.Thm_FoundationsRL_EluderUCB_ville_finite_horizon
import Theorems.hex_3f.hex_66.Thm_FoundationsRL_EluderUCB_reward_hoeffding_step

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.EluderUCB.L10sAux
open FoundationsRL.EluderUCB

lemma lintegral_mul_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (g : Ω → ℝ) (hgm : Measurable g) (hg : Integrable g P)
    (hg0 : 0 ≤ᵐ[P] g) (H : Ω → ℝ≥0∞) (hH : Measurable[m] H) :
    ∫⁻ ω, H ω * ENNReal.ofReal (g ω) ∂P = ∫⁻ ω, H ω * ENNReal.ofReal ((P[g | m]) ω) ∂P := by
  have hcm : Measurable (P[g | m]) :=
    (stronglyMeasurable_condExp (m := m) (μ := P) (f := g)).measurable.mono hm le_rfl
  have key : ∀ φ : Ω → ℝ, Measurable φ → ∫⁻ ω, H ω * ENNReal.ofReal (φ ω) ∂P =
      ∫⁻ ω, H ω ∂((P.withDensity (fun ω => ENNReal.ofReal (φ ω))).trim hm) := by
    intro φ hφ
    rw [lintegral_trim hm hH, lintegral_withDensity_eq_lintegral_mul _
      hφ.ennreal_ofReal (hH.mono hm le_rfl)]
    congr 1; funext ω; simp [mul_comm]
  rw [key g hgm, key _ hcm]
  congr 1
  refine @Measure.ext Ω m _ _ fun s hs => ?_
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
    withDensity_apply _ (hm s hs), withDensity_apply _ (hm s hs),
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn (ae_restrict_of_ae hg0),
    ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg hg0)),
    setIntegral_condExp hm hg hs]

lemma real_ineq1 (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  have h1 := Real.add_one_le_exp (-x)
  have hp := Real.exp_pos x
  calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
    _ = 1 := by rw [← Real.exp_add]; simp

lemma real_ineq2 (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1) : Real.exp (-(3 / 8) * g) ≤ 1 - g / 4 := by
  have h := Real.add_one_le_exp ((3 / 8) * g)
  have e1 : Real.exp (-(3 / 8) * g) * Real.exp ((3 / 8) * g) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-(3 / 8) * g)
  have h2 : Real.exp (-(3 / 8) * g) * ((3 / 8) * g + 1) ≤ 1 := by
    calc Real.exp (-(3 / 8) * g) * ((3 / 8) * g + 1)
        ≤ Real.exp (-(3 / 8) * g) * Real.exp ((3 / 8) * g) := mul_le_mul_of_nonneg_left h hp.le
      _ = 1 := e1
  by_contra hc
  push Not at hc
  have h3 : (1 - g / 4) * ((3 / 8) * g + 1) < Real.exp (-(3 / 8) * g) * ((3 / 8) * g + 1) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  nlinarith

lemma step {Ω Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Act]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓗 : Filtration ℕ mΩ)
    (M : Kernel Act ℝ) [IsMarkovKernel M] (hM : ∀ p, M p (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmeas : Measurable (meanReward M)) (hfs01 : ∀ p, meanReward M p ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) (π : ℕ → Ω → Act) (r : ℕ → Ω → ℝ) (hproc : IsStructuredBanditProcess P 𝓗 M T π r)
    (f : Act → ℝ) (hf : Measurable f) (hf01 : ∀ p, f p ∈ Set.Icc (0 : ℝ) 1)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (G : Ω → ℝ≥0∞) (hG : Measurable[𝓗 (t - 1)] G) :
    ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (
      (P[fun ω' => (f (π t ω') - meanReward M (π t ω')) ^ 2 | 𝓗 (t - 1)]) ω / 4
      + (f (π t ω) - meanReward M (π t ω)) * (r t ω - meanReward M (π t ω))
      - (f (π t ω) - meanReward M (π t ω)) ^ 2 / 2)) ∂P ≤ ∫⁻ ω, G ω ∂P := by
  have hm : 𝓗 (t - 1) ≤ mΩ := 𝓗.le _
  set fs := meanReward M with hfs_def
  set g : Ω → ℝ := fun ω' => (f (π t ω') - fs (π t ω')) ^ 2 with hg_def
  set c := P[g | 𝓗 (t - 1)] with hc_def
  have hπpre : Measurable[preRewardSigma 𝓗 π t] (π t) :=
    (comap_measurable (π t)).mono le_sup_right le_rfl
  have hπ : Measurable (π t) := (hproc.measurable_decision t ht).mono (𝓗.le t) le_rfl
  have ha : Measurable[preRewardSigma 𝓗 π t] (fun ω => f (π t ω) - fs (π t ω)) :=
    (hf.comp hπpre).sub (hmeas.comp hπpre)
  have hgm : Measurable g := ((hf.comp hπ).sub (hmeas.comp hπ)).pow_const 2
  have hg01 : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1 := by
    intro ω
    have h1 := hf01 (π t ω); have h2 := hfs01 (π t ω)
    simp only [Set.mem_Icc] at h1 h2
    refine ⟨sq_nonneg _, ?_⟩
    simp only [hg_def]
    nlinarith
  have hg_int : Integrable g P := Integrable.of_bound hgm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 ω).1]; exact (hg01 ω).2)
  have hcm : Measurable[𝓗 (t - 1)] c := (stronglyMeasurable_condExp (m := 𝓗 (t - 1)) (μ := P) (f := g)).measurable
  have hc0 : 0 ≤ᵐ[P] c := condExp_nonneg (ae_of_all _ fun ω => (hg01 ω).1)
  have hc1 : c ≤ᵐ[P] fun _ => (1 : ℝ) := by
    have := condExp_mono (m := 𝓗 (t - 1)) hg_int (integrable_const (1 : ℝ))
      (ae_of_all _ fun ω => (hg01 ω).2)
    rwa [condExp_const hm] at this
  have hGpre : Measurable[preRewardSigma 𝓗 π t] G := hG.mono le_sup_left le_rfl
  have hcpre : Measurable[preRewardSigma 𝓗 π t] c := hcm.mono le_sup_left le_rfl
  set G' : Ω → ℝ≥0∞ := fun ω => G ω * ENNReal.ofReal (Real.exp (c ω / 4)) *
    ENNReal.ofReal (Real.exp (-(3 / 8) * g ω)) with hG'_def
  have hG'm : Measurable[preRewardSigma 𝓗 π t] G' := by
    refine (hGpre.mul ?_).mul ?_
    · exact (Real.measurable_exp.comp (hcpre.div_const 4)).ennreal_ofReal
    · exact (Real.measurable_exp.comp ((ha.pow_const 2).const_mul _)).ennreal_ofReal
  have key := reward_hoeffding_step P 𝓗 M hM hmeas T π r hproc t ht G' hG'm
    (fun ω => f (π t ω) - fs (π t ω)) ha
  have hH : Measurable[𝓗 (t - 1)] (fun ω => G ω * ENNReal.ofReal (Real.exp (c ω / 4))) :=
    hG.mul (Real.measurable_exp.comp (hcm.div_const 4)).ennreal_ofReal
  set H := fun ω => G ω * ENNReal.ofReal (Real.exp (c ω / 4)) with hH_def
  have hHm : Measurable H := hH.mono hm le_rfl
  calc ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (c ω / 4
        + (f (π t ω) - fs (π t ω)) * (r t ω - fs (π t ω))
        - (f (π t ω) - fs (π t ω)) ^ 2 / 2)) ∂P
      = ∫⁻ ω, G' ω * ENNReal.ofReal (Real.exp ((f (π t ω) - fs (π t ω)) *
          (r t ω - fs (π t ω)) - (f (π t ω) - fs (π t ω)) ^ 2 / 8)) ∂P := by
        refine lintegral_congr fun ω => ?_
        have : Real.exp (c ω / 4 + (f (π t ω) - fs (π t ω)) * (r t ω - fs (π t ω))
            - (f (π t ω) - fs (π t ω)) ^ 2 / 2) = Real.exp (c ω / 4) *
            Real.exp (-(3 / 8) * g ω) * Real.exp ((f (π t ω) - fs (π t ω)) *
            (r t ω - fs (π t ω)) - (f (π t ω) - fs (π t ω)) ^ 2 / 8) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [hg_def]; ring
        rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp only [hG'_def]; ring
    _ ≤ ∫⁻ ω, G' ω ∂P := key
    _ ≤ ∫⁻ ω, G ω ∂P := by
        by_cases hGtop : ∫⁻ ω, G ω ∂P = ⊤
        · rw [hGtop]; exact le_top
        have hle1 : ∫⁻ ω, G' ω ∂P ≤ ∫⁻ ω, H ω * ENNReal.ofReal (1 - g ω / 4) ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [hG'_def, hH_def]
          gcongr
          exact real_ineq2 _ (hg01 ω).1 (hg01 ω).2
        have hsum1 : ∫⁻ ω, H ω * ENNReal.ofReal (1 - g ω / 4) ∂P +
            ∫⁻ ω, H ω * ENNReal.ofReal (g ω / 4) ∂P = ∫⁻ ω, H ω ∂P := by
          have hm1 : Measurable (fun ω => H ω * ENNReal.ofReal (1 - g ω / 4)) :=
            hHm.mul (((hgm.div_const 4).const_sub 1).ennreal_ofReal)
          rw [← lintegral_add_left hm1]
          refine lintegral_congr fun ω => ?_
          rw [← mul_add, ← ENNReal.ofReal_add (by linarith [(hg01 ω).2])
            (by linarith [(hg01 ω).1])]
          simp
        have hsum2 : ∫⁻ ω, H ω * ENNReal.ofReal (1 - c ω / 4) ∂P +
            ∫⁻ ω, H ω * ENNReal.ofReal (c ω / 4) ∂P = ∫⁻ ω, H ω ∂P := by
          have hcm' : Measurable c := hcm.mono hm le_rfl
          have hm1 : Measurable (fun ω => H ω * ENNReal.ofReal (1 - c ω / 4)) :=
            hHm.mul (((hcm'.div_const 4).const_sub 1).ennreal_ofReal)
          rw [← lintegral_add_left hm1]
          refine lintegral_congr_ae ?_
          filter_upwards [hc0, hc1] with ω h0 h1
          simp only [Pi.zero_apply] at h0
          rw [← mul_add, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          simp
        have hid : ∫⁻ ω, H ω * ENNReal.ofReal (g ω / 4) ∂P =
            ∫⁻ ω, H ω * ENNReal.ofReal (c ω / 4) ∂P := by
          have e1 : ∀ x : ℝ, ENNReal.ofReal (x / 4) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal x := by
            intro x; rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
          have e2 : ∀ φ : Ω → ℝ, ∫⁻ ω, H ω * ENNReal.ofReal (φ ω / 4) ∂P =
              ∫⁻ ω, (H ω * ENNReal.ofReal (1 / 4)) * ENNReal.ofReal (φ ω) ∂P := by
            intro φ; refine lintegral_congr fun ω => ?_; rw [e1]; simp only [hH_def]; ring
          rw [e2 g, e2 c]
          exact lintegral_mul_condExp hm P g hgm hg_int (ae_of_all _ fun ω => (hg01 ω).1) _
            (hH.mul measurable_const)
        have hHfin : ∫⁻ ω, H ω ∂P ≠ ⊤ := by
          have : ∫⁻ ω, H ω ∂P ≤ ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (1 / 4)) ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [hc1] with ω h1
            show G ω * ENNReal.ofReal (Real.exp (c ω / 4)) ≤ _
            have h1' : c ω ≤ 1 := h1
            gcongr
          refine ne_top_of_le_ne_top ?_ this
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_ne_top hGtop ENNReal.ofReal_ne_top
        have hXfin : ∫⁻ ω, H ω * ENNReal.ofReal (c ω / 4) ∂P ≠ ⊤ :=
          ne_top_of_le_ne_top hHfin (hsum2 ▸ le_add_self)
        have e1 := ENNReal.eq_sub_of_add_eq hXfin (hid ▸ hsum1)
        have e2 := ENNReal.eq_sub_of_add_eq hXfin hsum2
        refine hle1.trans (le_of_eq_of_le (e1.trans e2.symm) ?_)
        refine lintegral_mono fun ω => ?_
        simp only [hH_def]
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        calc G ω * ENNReal.ofReal (Real.exp (c ω / 4) * (1 - c ω / 4))
            ≤ G ω * ENNReal.ofReal 1 :=
              by gcongr; exact real_ineq1 _
          _ = G ω := by simp

end FoundationsRL.EluderUCB.L10sAux

open FoundationsRL.EluderUCB

theorem solution {Ω Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Act]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓗 : Filtration ℕ mΩ)
    (M : Kernel Act ℝ) [IsMarkovKernel M] (hM : ∀ p, M p (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (F : Set (Act → ℝ)) (hfin : F.Finite)
    (hF : ∀ f ∈ F, Measurable f ∧ ∀ p, f p ∈ Set.Icc (0 : ℝ) 1)
    (hstar : meanReward M ∈ F) (T : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (π : ℕ → Ω → Act) (r : ℕ → Ω → ℝ) (fhat : ℕ → Ω → Act → ℝ)
    (hproc : IsStructuredBanditProcess P 𝓗 M T π r)
    (hmin : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc 1 T,
      IsEmpiricalMinimizer F (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) :
    P {ω | ¬ ((∀ t ∈ Finset.Icc 1 T,
          meanReward M ∈ confidenceSet F (8 * Real.log (F.ncard / δ))
            (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) ∧
        ∀ τ ∈ Finset.Icc 1 T,
          ∀ f ∈ confidenceSet F (8 * Real.log (F.ncard / δ))
            (fun i => π i ω) (fun i => r i ω) τ (fhat τ ω),
            ∑ t ∈ Finset.Ico 1 τ,
              (P[fun ω' => (f (π t ω') - meanReward M (π t ω')) ^ 2 | 𝓗 (t - 1)]) ω ≤
                4 * (8 * Real.log (F.ncard / δ)))} ≤ ENNReal.ofReal δ := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1
  push Not at hδ1
  set S := hfin.toFinset with hS
  have hcard : F.ncard = S.card := Set.ncard_eq_toFinset_card F hfin
  have hSne : S.Nonempty := ⟨_, by simpa [hS] using hstar⟩
  have hcard1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hSne.card_pos
  set L := Real.log (F.ncard / δ) with hL_def
  have hL : 0 < L := by
    rw [hL_def, hcard]
    exact Real.log_pos ((one_lt_div hδ).2 (by linarith))
  set fs := meanReward M with hfs_def
  have hfsm := (hF fs hstar).1
  have hfs01 := (hF fs hstar).2
  -- the exponential increments
  let c : (Act → ℝ) → ℕ → Ω → ℝ := fun f t =>
    P[fun ω' => (f (π t ω') - fs (π t ω')) ^ 2 | 𝓗 (t - 1)]
  let Z : (Act → ℝ) → ℕ → Ω → ℝ := fun f t ω =>
    c f t ω / 4 + (f (π t ω) - fs (π t ω)) * (r t ω - fs (π t ω))
      - (f (π t ω) - fs (π t ω)) ^ 2 / 2
  let E : (Act → ℝ) → Set Ω := fun f =>
    {ω | ∃ τ ∈ Finset.Icc 1 (T + 1), L ≤ ∑ t ∈ Finset.Ico 1 τ, Z f t ω}
  have hE : ∀ f ∈ S, P (E f) ≤ ENNReal.ofReal (Real.exp (-L)) := by
    intro f hfS
    have hfF : f ∈ F := by simpa [hS] using hfS
    obtain ⟨hfm, hf01⟩ := hF f hfF
    refine ville_finite_horizon P 𝓗 T (Z f) ?_ ?_ L
    · intro t ht
      have hπ := hproc.measurable_decision t ht
      have hr := hproc.measurable_reward t ht
      have hc : Measurable[𝓗 t] (c f t) :=
        (stronglyMeasurable_condExp (m := 𝓗 (t - 1)) (μ := P)).measurable.mono
          (𝓗.mono (Nat.sub_le t 1)) le_rfl
      have ha : Measurable[𝓗 t] (fun ω => f (π t ω) - fs (π t ω)) :=
        (hfm.comp hπ).sub (hfsm.comp hπ)
      exact ((hc.div_const 4).add (ha.mul (hr.sub (hfsm.comp hπ)))).sub
        ((ha.pow_const 2).div_const 2)
    · intro t ht G hG
      exact L10sAux.step P 𝓗 M hM hfsm hfs01 T π r hproc f hfm hf01 t ht G hG
  -- almost-sure facts
  have hae : ∀ᵐ ω ∂P, (∀ t ∈ Finset.Icc 1 T,
      IsEmpiricalMinimizer F (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) ∧
      ∀ f ∈ S, ∀ t ∈ Finset.Icc 1 T, 0 ≤ c f t ω := by
    refine hmin.and ?_
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all_finset]
    intro t _
    exact condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
  -- inclusion
  have hsub : {ω | ¬ ((∀ t ∈ Finset.Icc 1 T,
          meanReward M ∈ confidenceSet F (8 * L)
            (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) ∧
        ∀ τ ∈ Finset.Icc 1 T,
          ∀ f ∈ confidenceSet F (8 * L)
            (fun i => π i ω) (fun i => r i ω) τ (fhat τ ω),
            ∑ t ∈ Finset.Ico 1 τ,
              (P[fun ω' => (f (π t ω') - meanReward M (π t ω')) ^ 2 | 𝓗 (t - 1)]) ω ≤
                4 * (8 * L))} ⊆
      (⋃ f ∈ S, E f) ∪ {ω | ¬ ((∀ t ∈ Finset.Icc 1 T,
      IsEmpiricalMinimizer F (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) ∧
      ∀ f ∈ S, ∀ t ∈ Finset.Icc 1 T, 0 ≤ c f t ω)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
      not_not] at hcon
    obtain ⟨hnE, hmin', hc0⟩ := hcon
    have hlt : ∀ f ∈ F, ∀ τ ∈ Finset.Icc 1 (T + 1), ∑ t ∈ Finset.Ico 1 τ, Z f t ω < L := by
      intro f hf τ hτ
      have := hnE f (by simpa [hS] using hf)
      simp only [E, Set.mem_setOf_eq, not_exists, not_and, not_le] at this
      exact this τ hτ
    apply hω
    refine ⟨fun t ht => ?_, fun τ hτ f hf => ?_⟩
    · obtain ⟨hgF, hgmin⟩ := hmin' t ht
      set g := fhat t ω
      refine ⟨hstar, ?_⟩
      have hZ := hlt g hgF t (by simp only [Finset.mem_Icc] at ht ⊢; omega)
      have hc := Finset.sum_nonneg (fun i (hi : i ∈ Finset.Ico 1 t) =>
        hc0 g (by simpa [hS] using hgF) i (by simp only [Finset.mem_Icc, Finset.mem_Ico] at ht hi ⊢; omega))
      have hid : ∑ i ∈ Finset.Ico 1 t, (fs (π i ω) - r i ω) ^ 2 =
          ∑ i ∈ Finset.Ico 1 t, ((g (π i ω) - r i ω) ^ 2 + 2 * Z g i ω - c g i ω / 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Z]; ring
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_div] at hid
      show ∑ i ∈ Finset.Ico 1 t, (fs (π i ω) - r i ω) ^ 2 ≤
        ∑ i ∈ Finset.Ico 1 t, (g (π i ω) - r i ω) ^ 2 + 8 * L
      linarith
    · obtain ⟨hfF, hfconf⟩ := hf
      obtain ⟨hgF, hgmin⟩ := hmin' τ hτ
      have hgle := hgmin fs hstar
      have hZ := hlt f hfF τ (by simp only [Finset.mem_Icc] at hτ ⊢; omega)
      have hid : ∑ i ∈ Finset.Ico 1 τ, (f (π i ω) - r i ω) ^ 2 =
          ∑ i ∈ Finset.Ico 1 τ, ((fs (π i ω) - r i ω) ^ 2 - 2 * Z f i ω + c f i ω / 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Z]; ring
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_div] at hid
      show ∑ i ∈ Finset.Ico 1 τ, c f i ω ≤ 4 * (8 * L)
      simp only at hfconf hgle
      linarith
  calc P _ ≤ P ((⋃ f ∈ S, E f) ∪ {ω | ¬ ((∀ t ∈ Finset.Icc 1 T,
      IsEmpiricalMinimizer F (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) ∧
      ∀ f ∈ S, ∀ t ∈ Finset.Icc 1 T, 0 ≤ c f t ω)}) := measure_mono hsub
    _ ≤ P (⋃ f ∈ S, E f) + P {ω | ¬ ((∀ t ∈ Finset.Icc 1 T,
      IsEmpiricalMinimizer F (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) ∧
      ∀ f ∈ S, ∀ t ∈ Finset.Icc 1 T, 0 ≤ c f t ω)} := measure_union_le _ _
    _ = P (⋃ f ∈ S, E f) := by rw [ae_iff.1 hae, add_zero]
    _ ≤ ∑ f ∈ S, P (E f) := measure_biUnion_finset_le _ _
    _ ≤ ∑ f ∈ S, ENNReal.ofReal (Real.exp (-L)) := Finset.sum_le_sum hE
    _ = ENNReal.ofReal δ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), Real.exp_neg, hL_def,
        Real.exp_log (by rw [hcard]; positivity), hcard]
      congr 1
      field_simp

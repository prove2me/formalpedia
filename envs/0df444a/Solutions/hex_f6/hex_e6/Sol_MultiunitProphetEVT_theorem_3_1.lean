-- Prove2me | solution 1 for MultiunitProphetEVT.theorem_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:38:25.955622+00:00
-- url     : https://prove2.me/submissions/0efbf3ae-976a-4b04-a5af-50b147c88c03
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq
import Theorems.hex_13.hex_45.Thm_MultiunitProphetEVT_proposition_6_3
import Theorems.hex_a1.hex_9e.Thm_MultiunitProphetEVT_proposition_6_4
import Theorems.hex_a7.hex_84.Thm_MultiunitProphetEVT_proposition_6_5
import Theorems.hex_e3.hex_a5.Thm_MultiunitProphetEVT_theorem_6_10
import Theorems.hex_87.hex_fc.Thm_MultiunitProphetEVT_U_eventually_pos
import Theorems.hex_be.hex_ca.Thm_MultiunitProphetEVT_rightEndpoint_of_neg
import Theorems.hex_58.hex_36.Thm_MultiunitProphetEVT_remark_C_4
import Theorems.hex_2f.hex_ad.Thm_MultiunitProphetEVT_not_integrable_of_one_lt
import Theorems.hex_41.hex_81.Thm_MultiunitProphetEVT_dp_ratio_gamma_one

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-- `f ∼ c u`, `g ∼ d u` with `d ≠ 0` gives `f / g → c / d`. -/
private lemma ratio_of_isLittleO {f g u : ℕ → ℝ} {c d : ℝ} (hd : d ≠ 0)
    (hu : ∀ᶠ n in atTop, u n ≠ 0)
    (hf : (fun n => f n - c * u n) =o[atTop] u) (hg : (fun n => g n - d * u n) =o[atTop] u) :
    Tendsto (fun n => f n / g n) atTop (nhds (c / d)) := by
  have key : ∀ (h : ℕ → ℝ) (e : ℝ), (fun n => h n - e * u n) =o[atTop] u →
      Tendsto (fun n => h n / u n) atTop (nhds e) := by
    intro h e he
    have h2 := (he.tendsto_div_nhds_zero).add_const e
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [hu] with n hn
    field_simp
    ring
  have := (key f c hf).div (key g d hg) hd
  refine this.congr' ?_
  filter_upwards [hu] with n hn
  exact div_div_div_cancel_right₀ hn _ _

/-- `f - (a - c·e) = o(e)` with `e → 0` gives `f → a`. -/
private lemma tendsto_of_isLittleO_endpoint {f e : ℕ → ℝ} {a c : ℝ}
    (he : Tendsto e atTop (nhds 0)) (hf : (fun n => f n - (a - c * e n)) =o[atTop] e) :
    Tendsto f atTop (nhds a) := by
  have h1 : Tendsto (fun n => f n - (a - c * e n)) atTop (nhds 0) :=
    hf.trans_tendsto he
  have h2 : Tendsto (fun n => (f n - (a - c * e n)) + (a - c * e n)) atTop
      (nhds (0 + (a - c * 0))) := h1.add (tendsto_const_nhds.sub (he.const_mul c))
  simp only [zero_add, mul_zero, sub_zero, sub_add_cancel] at h2
  exact h2

private lemma topKSum_abs_le {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    |topKSum k x| ≤ ∑ i, |x i| := by
  unfold topKSum
  have hb : ∀ S : {S : Finset (Fin n) // S.card = k}, |∑ i ∈ S.1, x i| ≤ ∑ i, |x i| := by
    intro S
    calc |∑ i ∈ S.1, x i| ≤ ∑ i ∈ S.1, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |x i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => abs_nonneg _)
  rcases isEmpty_or_nonempty {S : Finset (Fin n) // S.card = k} with h | h
  · rw [Real.iSup_of_isEmpty, abs_zero]
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  · have hbdd : BddAbove (Set.range fun S : {S : Finset (Fin n) // S.card = k} => ∑ i ∈ S.1, x i) :=
      (Set.finite_range _).bddAbove
    rw [abs_le]
    have S0 := h.some
    constructor
    · have := (abs_le.mp (hb S0)).1
      exact this.trans (le_ciSup hbdd S0)
    · exact ciSup_le fun S => (abs_le.mp (hb S)).2

private lemma topKSum_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (n k : ℕ) :
    Integrable (fun x : Fin n → ℝ => topKSum k x) (Measure.pi fun _ : Fin n => μ) := by
  have hmeas : Measurable (fun x : Fin n → ℝ => topKSum k x) := by
    unfold topKSum
    refine Measurable.iSup fun S => ?_
    exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hint : Integrable (fun x : Fin n → ℝ => ∑ i, |x i|) (Measure.pi fun _ : Fin n => μ) :=
    integrable_finsetSum _ (fun i _ => (integrable_eval hmean).abs)
  refine hint.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact topKSum_abs_le k x

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (γ : ℝ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    (γ ∈ Ioo (0 : ℝ) 1 → ∃ v : ℕ → ℝ, IsVSeq γ v ∧ ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ => dpVal μ n k / prophetVal μ n k) atTop
        (nhds ((1 - γ) ^ (1 - γ) * v k * Real.Gamma k / Real.Gamma (k + 1 - γ)))) ∧
    (γ ∉ Ioo (0 : ℝ) 1 → ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ => dpVal μ n k / prophetVal μ n k) atTop (nhds 1)) := by
  have hfin : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      Integrable (fun x : Fin n → ℝ => topKSum k x) (Measure.pi fun _ : Fin n => μ) :=
    fun k => Eventually.of_forall fun n => topKSum_integrable μ hmean n k
  have hUpos := U_eventually_pos μ hμ γ hD
  have hUne : ∀ᶠ n : ℕ in atTop, U μ n ≠ 0 := hUpos.mono fun n hn => hn.ne'
  constructor
  · intro hγ
    obtain ⟨v, hv, hdp⟩ := proposition_6_3 μ hμ γ hγ hD
    refine ⟨v, hv, fun k hk => ?_⟩
    have hpr := (theorem_6_10 μ γ hD k hk (hfin k)).1 hγ
    have h1γ : (0 : ℝ) < 1 - γ := by linarith [hγ.2]
    have hG : 0 < Real.Gamma ((k : ℝ) + 1 - γ) := Real.Gamma_pos_of_pos (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [hγ.2])
    have hGk : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast hk)
    have hd : Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k) ≠ 0 := by positivity
    have := ratio_of_isLittleO hd hUne (hdp k hk) hpr
    convert this using 2
    have hpow : (1 - γ) ^ (1 - γ) = (1 - γ) / (1 - γ) ^ γ := by
      rw [Real.rpow_sub h1γ, Real.rpow_one]
    rw [hpow]
    have : (0 : ℝ) < (1 - γ) ^ γ := Real.rpow_pos_of_pos h1γ γ
    field_simp
  · intro hγ k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hcases : γ < 0 ∨ γ = 0 ∨ γ = 1 ∨ 1 < γ := by
      simp only [mem_Ioo, not_and_or, not_lt] at hγ
      rcases hγ with h | h
      · rcases h.lt_or_eq with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases h.lt_or_eq with h' | h'
        · exact Or.inr (Or.inr (Or.inr h'))
        · exact Or.inr (Or.inr (Or.inl h'.symm))
    rcases hcases with hneg | hzero | hone | hbig
    · -- Weibull case
      obtain ⟨xs, hxs0, hxs, hUlim⟩ := rightEndpoint_of_neg μ hμ γ hneg hD
      obtain ⟨v, -, hdp⟩ := proposition_6_4 μ hμ γ hneg hD xs hxs
      have hpr := (theorem_6_10 μ γ hD k hk (hfin k)).2.2 hneg xs hxs
      have he : Tendsto (fun n : ℕ => xs - U μ n) atTop (nhds 0) := by
        have := (tendsto_const_nhds (x := xs)).sub hUlim
        rwa [sub_self] at this
      have h1 := tendsto_of_isLittleO_endpoint he (hdp k hk)
      have h2 := tendsto_of_isLittleO_endpoint he hpr
      have := h1.div h2 (by positivity)
      rwa [div_self (by positivity)] at this
    · -- Gumbel case
      subst hzero
      have hdp := proposition_6_5 μ hμ hD k hk
      have hpr := (theorem_6_10 μ 0 hD k hk (hfin k)).2.1 rfl
      have ha := remark_C_4 μ hμ hD
      have hpr' : (fun n : ℕ => prophetVal μ n k - k * U μ n) =o[atTop] (fun n : ℕ => U μ n) := by
        have h1 := hpr.trans ha
        have h2 : (fun n : ℕ => (∑ r ∈ Finset.Icc 1 k, (-digamma r)) *
            (U μ (Real.exp 1 * n) - U μ n)) =o[atTop] (fun n : ℕ => U μ n) :=
          ha.const_mul_left _
        refine (h1.add h2).congr_left (fun n => ?_)
        ring
      have := ratio_of_isLittleO (c := (k : ℝ)) (d := (k : ℝ)) hk0.ne' hUne hdp hpr'
      rwa [div_self hk0.ne'] at this
    · subst hone
      exact dp_ratio_gamma_one μ hμ hmean hD k hk
    · exact absurd hmean (not_integrable_of_one_lt μ hμ γ hbig hD)

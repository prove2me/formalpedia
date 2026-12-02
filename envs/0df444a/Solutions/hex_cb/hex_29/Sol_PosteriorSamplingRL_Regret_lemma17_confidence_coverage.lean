-- Prove2me | solution 1 for PosteriorSamplingRL.Regret.lemma17_confidence_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:17:46.451275+00:00
-- url     : https://prove2.me/submissions/403f5b3d-104d-4b4d-aec9-955cd8ade4fb

import Mathlib
import Definitions.hex_1a.hex_4a.Def_PosteriorSamplingRL_Regret_Confidence
import Theorems.hex_a4.hex_ab.Thm_PosteriorSamplingRL_Regret_lemma2_dynamic_programming

open MeasureTheory ProbabilityTheory


namespace PosteriorSamplingRL.Regret.AuxLib

section basics


open PosteriorSamplingRL.Regret

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

lemma meanReward_mem (F : MDPFamily S A Θ) (θ : Θ) (s : Fin S) (a : Fin A) :
    0 ≤ meanReward F θ s a ∧ meanReward F θ s a ≤ 1 := by
  have := F.ν_markov s a
  have hae : ∀ᵐ r ∂(F.ν s a θ), r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact F.ν_support θ s a
  unfold meanReward
  constructor
  · exact integral_nonneg_of_ae (hae.mono fun r hr => hr.1)
  · calc ∫ r, r ∂(F.ν s a θ) ≤ ∫ _r, (1 : ℝ) ∂(F.ν s a θ) :=
          integral_mono_of_nonneg (hae.mono fun r hr => hr.1) (integrable_const _)
            (hae.mono fun r hr => hr.2)
      _ = 1 := by simp

lemma rewardAt_mem (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (j : ℕ) (s : Fin S) :
    0 ≤ rewardAt F θ π j s ∧ rewardAt F θ π j s ≤ 1 := by
  unfold rewardAt
  split_ifs
  · exact meanReward_mem F θ s _
  · exact ⟨le_refl _, zero_le_one⟩

lemma stepKernel_nonneg (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (j : ℕ) (s s' : Fin S) :
    0 ≤ stepKernel F θ π j s s' := by
  unfold stepKernel
  split_ifs
  · exact ((F.P_kernel θ) s _).1 s'
  · exact zero_le_one
  · exact le_refl _

lemma stepKernel_sum (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (j : ℕ) (s : Fin S) :
    ∑ s', stepKernel F θ π j s s' = 1 := by
  unfold stepKernel
  by_cases h : j < τ
  · simp only [h, dif_pos]; exact ((F.P_kernel θ) s _).2
  · simp only [h, dif_neg, not_false_eq_true]
    simp

lemma occ_nonneg (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    ∀ n s', 0 ≤ occ F θ π i s n s' := by
  intro n
  induction n with
  | zero => intro s'; simp only [occ]; split_ifs <;> norm_num
  | succ n ih =>
    intro s'
    simp only [occ]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (stepKernel_nonneg F θ π _ x s')

lemma occ_sum (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    ∀ n, ∑ s', occ F θ π i s n s' = 1 := by
  intro n
  induction n with
  | zero => simp [occ]
  | succ n ih =>
    simp only [occ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, stepKernel_sum, mul_one]
    exact ih

lemma value_nonneg (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    0 ≤ value F θ π i s := by
  unfold value stepDist
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s' _ =>
    mul_nonneg (occ_nonneg F θ π i s _ s') (rewardAt_mem F θ π j s').1

lemma value_le (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    (i ≤ τ → value F θ π i s ≤ ((τ : ℝ) - i)) ∧ value F θ π i s ≤ τ := by
  have h1 : value F θ π i s ≤ ((Finset.Ico i τ).card : ℝ) := by
    unfold value stepDist
    calc ∑ j ∈ Finset.Ico i τ, ∑ s', occ F θ π i s (j - i) s' * rewardAt F θ π j s'
        ≤ ∑ j ∈ Finset.Ico i τ, ∑ s', occ F θ π i s (j - i) s' * 1 := by
          gcongr with j _ s' _
          · exact occ_nonneg F θ π i s _ s'
          · exact (rewardAt_mem F θ π j s').2
      _ = ((Finset.Ico i τ).card : ℝ) := by
          simp_rw [mul_one, occ_sum]; simp
  rw [Nat.card_Ico] at h1
  constructor
  · intro h
    rw [Nat.cast_sub h] at h1; exact h1
  · calc value F θ π i s ≤ (((τ - i : ℕ)) : ℝ) := h1
      _ ≤ τ := by exact_mod_cast Nat.sub_le τ i

lemma dist_sum_mul_le {ρ : Fin S → ℝ} (hρ : IsDist ρ) (g : Fin S → ℝ) (c : ℝ)
    (hg : ∀ s, g s ≤ c) : ∑ s, ρ s * g s ≤ c := by
  calc ∑ s, ρ s * g s ≤ ∑ s, ρ s * c := by
        gcongr with s; exact hρ.1 s; exact hg s
    _ = c := by rw [← Finset.sum_mul, hρ.2, one_mul]

lemma dist_le_sum_mul {ρ : Fin S → ℝ} (hρ : IsDist ρ) (g : Fin S → ℝ) (c : ℝ)
    (hg : ∀ s, c ≤ g s) : c ≤ ∑ s, ρ s * g s := by
  calc c = ∑ s, ρ s * c := by rw [← Finset.sum_mul, hρ.2, one_mul]
    _ ≤ ∑ s, ρ s * g s := by
        gcongr with s; exact hρ.1 s; exact hg s

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma Δ_nonneg (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (hτ : 1 ≤ τ)
    (hsel : ∀ θ, IsOptimal F θ (sel θ)) (k : ℕ) (ω : Ω) : 0 ≤ R.Δ k ω := by
  unfold PSRLRun.Δ
  apply dist_le_sum_mul hρ
  intro s
  have := hsel (R.Mstar ω) (sel (R.Msamp k ω)) 0 (by omega) s
  linarith

lemma Δ_le (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (k : ℕ) (ω : Ω) : R.Δ k ω ≤ τ := by
  unfold PSRLRun.Δ
  apply dist_sum_mul_le hρ
  intro s
  have h1 := (value_le F (R.Mstar ω) (sel (R.Mstar ω)) 0 s).2
  have h2 := value_nonneg F (R.Mstar ω) (sel (R.Msamp k ω)) 0 s
  linarith

lemma Δtilde_le (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (k : ℕ) (ω : Ω) :
    R.Δtilde k ω ≤ τ := by
  unfold PSRLRun.Δtilde
  apply dist_sum_mul_le hρ
  intro s
  have h1 := (value_le F (R.Msamp k ω) (sel (R.Msamp k ω)) 0 s).2
  have h2 := value_nonneg F (R.Mstar ω) (sel (R.Msamp k ω)) 0 s
  linarith

lemma Δtilde_ge (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (k : ℕ) (ω : Ω) :
    -(τ : ℝ) ≤ R.Δtilde k ω := by
  unfold PSRLRun.Δtilde
  apply dist_le_sum_mul hρ
  intro s
  have h1 := (value_le F (R.Mstar ω) (sel (R.Msamp k ω)) 0 s).2
  have h2 := value_nonneg F (R.Msamp k ω) (sel (R.Msamp k ω)) 0 s
  linarith

lemma Δ_eq_zero_of_A (R : PSRLRun F ρ f sel μ) (hA : A = 1) (k : ℕ) (ω : Ω) : R.Δ k ω = 0 := by
  subst hA
  unfold PSRLRun.Δ
  have : sel (R.Mstar ω) = sel (R.Msamp k ω) := by
    funext s j; exact Subsingleton.elim _ _
  rw [this]; simp


end basics

section meas


open PosteriorSamplingRL.Regret

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

lemma measurable_meanReward (F : MDPFamily S A Θ) (s : Fin S) (a : Fin A) :
    Measurable fun θ => meanReward F θ s a := by
  unfold meanReward
  exact (StronglyMeasurable.integral_kernel (κ := F.ν s a) stronglyMeasurable_id).measurable

lemma measurable_rewardAt (F : MDPFamily S A Θ) (π : Policy S A τ) (j : ℕ) (s : Fin S) :
    Measurable fun θ => rewardAt F θ π j s := by
  unfold rewardAt
  split_ifs
  · exact measurable_meanReward F s _
  · exact measurable_const

lemma measurable_stepKernel (F : MDPFamily S A Θ) (π : Policy S A τ) (j : ℕ) (s s' : Fin S) :
    Measurable fun θ => stepKernel F θ π j s s' := by
  unfold stepKernel
  split_ifs
  · exact F.P_measurable s _ s'
  · exact measurable_const
  · exact measurable_const

lemma measurable_occ (F : MDPFamily S A Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    ∀ n s', Measurable fun θ => occ F θ π i s n s' := by
  intro n
  induction n with
  | zero => intro s'; simp only [occ]; exact measurable_const
  | succ n ih =>
    intro s'
    simp only [occ]
    exact Finset.measurable_sum _ fun x _ => (ih x).mul (measurable_stepKernel F π _ x s')

lemma measurable_value (F : MDPFamily S A Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    Measurable fun θ => value F θ π i s := by
  unfold value stepDist
  exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s' _ =>
    (measurable_occ F π i s _ s').mul (measurable_rewardAt F π j s')

/-- Joint measurability in the parameter and the policy. -/
lemma measurable_value_pair (F : MDPFamily S A Θ) (i : ℕ) (s : Fin S) :
    Measurable fun p : Θ × Policy S A τ => value F p.1 p.2 i s :=
  measurable_from_prod_countable_left fun π => measurable_value F π i s

lemma measurable_value_comp {Ω : Type} [MeasurableSpace Ω] (F : MDPFamily S A Θ)
    {sel : Θ → Policy S A τ} (hsel : Measurable sel) {M M' : Ω → Θ} (hM : Measurable M)
    (hM' : Measurable M') (i : ℕ) (s : Fin S) :
    Measurable fun ω => value F (M ω) (sel (M' ω)) i s := by
  have h1 : Measurable fun ω => (M ω, sel (M' ω)) := hM.prodMk (hsel.comp hM')
  have h2 := (measurable_value_pair F i s).comp h1
  exact h2

lemma measurable_sel_apply {Ω : Type} [MeasurableSpace Ω] {sel : Θ → Policy S A τ}
    (hsel : Measurable sel) {M : Ω → Θ} (hM : Measurable M) {s : Ω → Fin S} (hs : Measurable s)
    (j : Fin τ) : Measurable fun ω => sel (M ω) (s ω) j := by
  have h : Measurable fun p : Policy S A τ × Fin S => p.1 p.2 j :=
    measurable_from_prod_countable_left fun y =>
      (measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_id)
  exact h.comp ((hsel.comp hM).prodMk hs)

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_Δ (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    Measurable (R.Δ k) := by
  unfold PSRLRun.Δ
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul
    ((measurable_value_comp F hsel R.measurable_Mstar R.measurable_Mstar 0 s).sub
      (measurable_value_comp F hsel R.measurable_Mstar (R.measurable_Msamp k) 0 s))

lemma measurable_Δtilde (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    Measurable (R.Δtilde k) := by
  unfold PSRLRun.Δtilde
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul
    ((measurable_value_comp F hsel (R.measurable_Msamp k) (R.measurable_Msamp k) 0 s).sub
      (measurable_value_comp F hsel R.measurable_Mstar (R.measurable_Msamp k) 0 s))


end meas

section law


open PosteriorSamplingRL.Regret

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

/-- Pull-out: `∫ Y f = ∫ Y E[f|m]` for a bounded `m`-measurable `Y`. -/
lemma integral_mul_condExp {Ω : Type} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {Y f : Ω → ℝ} (hY : StronglyMeasurable[m] Y) (c : ℝ)
    (hYb : ∀ ω, ‖Y ω‖ ≤ c) (hf : Integrable f μ) :
    ∫ ω, Y ω * f ω ∂μ = ∫ ω, Y ω * (μ[f|m]) ω ∂μ := by
  have h1 : ∫ ω, (μ[Y * f|m]) ω ∂μ = ∫ ω, (Y * f) ω ∂μ := integral_condExp hm
  rw [show (fun ω => Y ω * f ω) = Y * f from rfl, ← h1]
  apply integral_congr_ae
  exact condExp_stronglyMeasurable_mul_of_bound hm hY hf c (ae_of_all _ hYb)

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_hist (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    Measurable (R.hist k) := by
  unfold PSRLRun.hist histOf
  apply measurable_pi_lambda
  intro l
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_lambda _ fun j => R.measurable_st l j
  · exact measurable_pi_lambda _ fun j =>
      measurable_sel_apply hsel (R.measurable_Msamp l) (R.measurable_st l j.castSucc) j
  · exact measurable_pi_lambda _ fun j => R.measurable_rw l j

lemma histSigma_le_before (R : PSRLRun F ρ f sel μ) (k : ℕ) :
    R.histSigma k ≤ beforeSigma sel R.Mstar R.Msamp R.st R.rw k := le_sup_right

lemma before_le (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    beforeSigma sel R.Mstar R.Msamp R.st R.rw k ≤ ‹MeasurableSpace Ω› := by
  refine sup_le (sup_le (R.measurable_Mstar.comap_le) ?_) (measurable_hist R hsel k).comap_le
  exact iSup₂_le fun l _ => (R.measurable_Msamp l).comap_le

lemma integrable_indicator_one {s : Set Ω} [IsFiniteMeasure μ] (hs : MeasurableSet s) :
    Integrable (s.indicator fun _ => (1 : ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hs

/-- Rectangles: `P(M_k ∈ B, H_{t_k} ∈ C) = P(M* ∈ B, H_{t_k} ∈ C)`. -/
lemma rect_eq (R : PSRLRun F ρ f sel μ) [IsProbabilityMeasure μ] (hsel : Measurable sel) (k : ℕ)
    {B : Set Θ} (hB : MeasurableSet B) {C : Set (Hist S A τ k)} (hC : MeasurableSet C) :
    μ ((fun ω => (R.Msamp k ω, R.hist k ω)) ⁻¹' (B ×ˢ C))
      = μ ((fun ω => (R.Mstar ω, R.hist k ω)) ⁻¹' (B ×ˢ C)) := by
  have hH := measurable_hist R hsel k
  set Y : Ω → ℝ := (R.hist k ⁻¹' C).indicator fun _ => (1 : ℝ) with hYdef
  have hYm : StronglyMeasurable[R.histSigma k] Y := by
    apply StronglyMeasurable.indicator stronglyMeasurable_const
    exact ⟨C, hC, rfl⟩
  have hYb : ∀ ω, ‖Y ω‖ ≤ 1 := by
    intro ω; simp only [hYdef, Set.indicator]; split_ifs <;> simp
  have hMs : MeasurableSet (R.Msamp k ⁻¹' B) := R.measurable_Msamp k hB
  have hMst : MeasurableSet (R.Mstar ⁻¹' B) := R.measurable_Mstar hB
  have e1 : ∀ (M : Ω → Θ), MeasurableSet (M ⁻¹' B) →
      μ.real ((fun ω => (M ω, R.hist k ω)) ⁻¹' (B ×ˢ C))
        = ∫ ω, Y ω * (M ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    intro M hM
    have : (fun ω => Y ω * (M ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω)
        = ((fun ω => (M ω, R.hist k ω)) ⁻¹' (B ×ˢ C)).indicator (fun _ => (1 : ℝ)) := by
      funext ω; simp only [hYdef, Set.indicator, Set.mem_preimage, Set.mem_prod]
      split_ifs <;> simp_all
    have hmeas : MeasurableSet ((fun ω => (M ω, R.hist k ω)) ⁻¹' (B ×ˢ C)) := by
      rw [Set.mk_preimage_prod]; exact hM.inter (hH hC)
    rw [this, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  have hbefore := before_le R hsel k
  have hYm' : StronglyMeasurable[beforeSigma sel R.Mstar R.Msamp R.st R.rw k] Y :=
    hYm.mono (histSigma_le_before R k)
  have step1 := integral_mul_condExp hbefore hYm' 1 hYb (integrable_indicator_one (μ := μ) hMs)
  have step2 := integral_mul_condExp (hH.comap_le) hYm 1 hYb (integrable_indicator_one (μ := μ) hMst)
  have hps := R.post_sample k B hB
  have eqv : ∫ ω, Y ω * (μ[(R.Msamp k ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
        beforeSigma sel R.Mstar R.Msamp R.st R.rw k]) ω ∂μ
      = ∫ ω, Y ω * (μ[(R.Mstar ⁻¹' B).indicator (fun _ => (1 : ℝ)) | R.histSigma k]) ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [hps] with ω hω
    rw [hω]; rfl
  have hreal : μ.real ((fun ω => (R.Msamp k ω, R.hist k ω)) ⁻¹' (B ×ˢ C))
      = μ.real ((fun ω => (R.Mstar ω, R.hist k ω)) ⁻¹' (B ×ˢ C)) := by
    rw [e1 _ hMs, e1 _ hMst, step1, eqv, ← step2]
  simpa [measureReal_def, ENNReal.toReal_eq_toReal_iff, measure_ne_top] using hreal

/-- The joint law of `(M_k, H_{t_k})` equals that of `(M*, H_{t_k})`. -/
lemma law_eq (R : PSRLRun F ρ f sel μ) [IsProbabilityMeasure μ] (hsel : Measurable sel) (k : ℕ) :
    μ.map (fun ω => (R.Msamp k ω, R.hist k ω)) = μ.map (fun ω => (R.Mstar ω, R.hist k ω)) := by
  have hH := measurable_hist R hsel k
  have m1 : Measurable fun ω => (R.Msamp k ω, R.hist k ω) := (R.measurable_Msamp k).prodMk hH
  have m2 : Measurable fun ω => (R.Mstar ω, R.hist k ω) := R.measurable_Mstar.prodMk hH
  have : IsProbabilityMeasure (μ.map fun ω => (R.Msamp k ω, R.hist k ω)) :=
    Measure.isProbabilityMeasure_map m1.aemeasurable
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨B, hB, C, hC, rfl⟩
    rw [Measure.map_apply m1 (hB.prod hC), Measure.map_apply m2 (hB.prod hC)]
    exact rect_eq R hsel k hB hC
  · rw [Measure.map_apply m1 MeasurableSet.univ, Measure.map_apply m2 MeasurableSet.univ]
    simp


end law

end PosteriorSamplingRL.Regret.AuxLib

namespace PosteriorSamplingRL.Regret.AuxTele

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]
  {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- `G_k = σ(M*, M_0, …, M_{k-1}, H_{t_k}) ∨ σ(M_k)`. -/
abbrev Gk (R : PSRLRun F ρ f sel μ) (k : ℕ) : MeasurableSpace Ω :=
  beforeSigma sel R.Mstar R.Msamp R.st R.rw k ⊔ MeasurableSpace.comap (R.Msamp k) inferInstance

/-- `D_j(s) = V^{M_k}_{µ_k,j}(s) - V^{M*}_{µ_k,j}(s)`. -/
noncomputable def Dk (R : PSRLRun F ρ f sel μ) (k j : ℕ) (ω : Ω) (s : Fin S) : ℝ :=
  value F (R.Msamp k ω) (sel (R.Msamp k ω)) j s - value F (R.Mstar ω) (sel (R.Msamp k ω)) j s

/-- The Bellman error at an arbitrary state `s`. -/
noncomputable def Ek (R : PSRLRun F ρ f sel μ) (k : ℕ) (j : Fin τ) (ω : Ω) (s : Fin S) : ℝ :=
  bellman F (R.Msamp k ω) (fun s => sel (R.Msamp k ω) s j)
      (value F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1)) s
    - bellman F (R.Mstar ω) (fun s => sel (R.Msamp k ω) s j)
      (value F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1)) s

lemma bellmanErr_eq (R : PSRLRun F ρ f sel μ) (k : ℕ) (j : Fin τ) (ω : Ω) :
    R.bellmanErr k j ω = Ek R k j ω (R.st k j.castSucc ω) := rfl

lemma Dk_step (R : PSRLRun F ρ f sel μ) (k : ℕ) (j : Fin τ) (ω : Ω) (s : Fin S) :
    Dk R k j ω s = Ek R k j ω s
      + ∑ s', F.P (R.Mstar ω) s (sel (R.Msamp k ω) s j) s' * Dk R k ((j : ℕ) + 1) ω s' := by
  have h1 := (lemma2_dynamic_programming S A τ Θ F (R.Msamp k ω) (sel (R.Msamp k ω))).1 j j.isLt s
  have h2 := (lemma2_dynamic_programming S A τ Θ F (R.Mstar ω) (sel (R.Msamp k ω))).1 j j.isLt s
  simp only [Fin.eta] at h1 h2
  unfold Dk Ek
  rw [h1, h2]
  unfold bellman
  rw [show ∑ s', F.P (R.Mstar ω) s (sel (R.Msamp k ω) s j) s' *
      (value F (R.Msamp k ω) (sel (R.Msamp k ω)) (↑j + 1) s'
        - value F (R.Mstar ω) (sel (R.Msamp k ω)) (↑j + 1) s')
      = ∑ s', F.P (R.Mstar ω) s (sel (R.Msamp k ω) s j) s' *
          value F (R.Msamp k ω) (sel (R.Msamp k ω)) (↑j + 1) s'
        - ∑ s', F.P (R.Mstar ω) s (sel (R.Msamp k ω) s j) s' *
          value F (R.Mstar ω) (sel (R.Msamp k ω)) (↑j + 1) s' by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro s' _; ring]
  ring

lemma Dk_tau (R : PSRLRun F ρ f sel μ) (k : ℕ) (ω : Ω) (s : Fin S) : Dk R k τ ω s = 0 := by
  unfold Dk
  rw [(lemma2_dynamic_programming S A τ Θ F (R.Msamp k ω) (sel (R.Msamp k ω))).2,
    (lemma2_dynamic_programming S A τ Θ F (R.Mstar ω) (sel (R.Msamp k ω))).2]
  simp

lemma Dk_abs (R : PSRLRun F ρ f sel μ) (k j : ℕ) (ω : Ω) (s : Fin S) : |Dk R k j ω s| ≤ τ := by
  unfold Dk
  have := value_nonneg F (R.Msamp k ω) (sel (R.Msamp k ω)) j s
  have := value_nonneg F (R.Mstar ω) (sel (R.Msamp k ω)) j s
  have := (value_le F (R.Msamp k ω) (sel (R.Msamp k ω)) j s).2
  have := (value_le F (R.Mstar ω) (sel (R.Msamp k ω)) j s).2
  rw [abs_le]; constructor <;> linarith

lemma bellman_mem (θ : Θ) (d : Fin S → Fin A) (V : Fin S → ℝ) (c : ℝ) (hV0 : ∀ s, 0 ≤ V s)
    (hVc : ∀ s, V s ≤ c) (s : Fin S) : 0 ≤ bellman F θ d V s ∧ bellman F θ d V s ≤ 1 + c := by
  unfold bellman
  have hr := meanReward_mem F θ s (d s)
  have hk := F.P_kernel θ s (d s)
  have h1 : 0 ≤ ∑ s', F.P θ s (d s) s' * V s' :=
    Finset.sum_nonneg fun s' _ => mul_nonneg (hk.1 s') (hV0 s')
  have h2 : ∑ s', F.P θ s (d s) s' * V s' ≤ c := by
    calc ∑ s', F.P θ s (d s) s' * V s' ≤ ∑ s', F.P θ s (d s) s' * c := by
          gcongr with s' _; exact hk.1 s'; exact hVc s'
      _ = c := by rw [← Finset.sum_mul, hk.2, one_mul]
  constructor <;> linarith [hr.1, hr.2]

lemma Ek_abs (R : PSRLRun F ρ f sel μ) (k : ℕ) (j : Fin τ) (ω : Ω) (s : Fin S) :
    |Ek R k j ω s| ≤ τ + 1 := by
  unfold Ek
  have hV0 := fun s => value_nonneg F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1) s
  have hVc := fun s => (value_le F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1) s).2
  have h1 := bellman_mem (F := F) (R.Msamp k ω) (fun s => sel (R.Msamp k ω) s j) _ _ hV0 hVc s
  have h2 := bellman_mem (F := F) (R.Mstar ω) (fun s => sel (R.Msamp k ω) s j) _ _ hV0 hVc s
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

section measurability

variable (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)

lemma Mstar_Gk (k : ℕ) : Measurable[Gk R k] R.Mstar :=
  (comap_measurable R.Mstar).mono (le_sup_of_le_left (le_sup_of_le_left le_sup_left)) le_rfl

lemma Msamp_Gk (k : ℕ) : Measurable[Gk R k] (R.Msamp k) :=
  (comap_measurable (R.Msamp k)).mono le_sup_right le_rfl

include hsel in
lemma Gk_le (k : ℕ) : Gk R k ≤ mΩ :=
  sup_le (before_le R hsel k) (R.measurable_Msamp k).comap_le

lemma Gk_le_pre (k : ℕ) (j : Fin τ) :
    Gk R k ≤ preSigma sel R.Mstar R.Msamp R.st R.rw k j
      ⊔ MeasurableSpace.comap (R.rw k j) inferInstance :=
  le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_rfl))

include hsel in
lemma pre_le (k : ℕ) (j : Fin τ) :
    preSigma sel R.Mstar R.Msamp R.st R.rw k j ⊔ MeasurableSpace.comap (R.rw k j) inferInstance
      ≤ mΩ := by
  refine sup_le (sup_le (sup_le (Gk_le R hsel k) ?_) ?_) (R.measurable_rw k j).comap_le
  · exact iSup₂_le fun i _ => (R.measurable_st k i).comap_le
  · exact iSup₂_le fun i _ => (R.measurable_rw k i).comap_le

lemma measurable_value_pair2 (F : MDPFamily S A Θ) (hsel : Measurable sel) (i : ℕ) (s : Fin S) :
    Measurable fun p : Θ × Θ => value F p.1 (sel p.2) i s := by
  have h1 : Measurable fun p : Θ × Θ => (p.1, sel p.2) := measurable_fst.prodMk (hsel.comp measurable_snd)
  have h2 := (measurable_value_pair F i s).comp h1
  exact h2

include hsel in
lemma Dk_meas_G (k j : ℕ) (s : Fin S) : Measurable[Gk R k] fun ω => Dk R k j ω s := by
  have hp1 : Measurable[Gk R k] fun ω => (R.Msamp k ω, R.Msamp k ω) :=
    (Msamp_Gk R k).prodMk (Msamp_Gk R k)
  have hp2 : Measurable[Gk R k] fun ω => (R.Mstar ω, R.Msamp k ω) :=
    (Mstar_Gk R k).prodMk (Msamp_Gk R k)
  have h1 := (measurable_value_pair2 F hsel j s).comp hp1
  have h2 := (measurable_value_pair2 F hsel j s).comp hp2
  have h3 := h1.sub h2
  exact h3

include hsel in
lemma Dk_meas (k j : ℕ) (s : Fin S) : Measurable fun ω => Dk R k j ω s :=
  (Dk_meas_G R hsel k j s).mono (Gk_le R hsel k) le_rfl

include hsel in
lemma Ek_meas (k : ℕ) (j : Fin τ) (s : Fin S) : Measurable fun ω => Ek R k j ω s := by
  unfold Ek bellman
  have hMk := R.measurable_Msamp k
  have hMs := R.measurable_Mstar
  have ha : Measurable fun ω => sel (R.Msamp k ω) s j :=
    measurable_sel_apply hsel hMk measurable_const j
  have hr : ∀ (M : Ω → Θ), Measurable M → Measurable fun ω => meanReward F (M ω) s (sel (R.Msamp k ω) s j) := by
    intro M hM
    have h : Measurable fun p : Θ × Fin A => meanReward F p.1 s p.2 :=
      measurable_from_prod_countable_left fun a => measurable_meanReward F s a
    exact h.comp (hM.prodMk ha)
  have hP : ∀ (M : Ω → Θ), Measurable M → ∀ s', Measurable fun ω => F.P (M ω) s (sel (R.Msamp k ω) s j) s' := by
    intro M hM s'
    have h : Measurable fun p : Θ × Fin A => F.P p.1 s p.2 s' :=
      measurable_from_prod_countable_left fun a => F.P_measurable s a s'
    exact h.comp (hM.prodMk ha)
  have hV : ∀ s', Measurable fun ω => value F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1) s' :=
    fun s' => measurable_value_comp F hsel hMk hMk _ s'
  exact ((hr _ hMk).add (Finset.measurable_sum _ fun s' _ => (hP _ hMk s').mul (hV s'))).sub
    ((hr _ hMs).add (Finset.measurable_sum _ fun s' _ => (hP _ hMs s').mul (hV s')))

include hsel in
lemma bellmanErr_meas (k : ℕ) (j : Fin τ) : Measurable (R.bellmanErr k j) := by
  have h : Measurable fun p : Ω × Fin S => Ek R k j p.1 p.2 :=
    measurable_from_prod_countable_left fun s => Ek_meas R hsel k j s
  have h2 := h.comp (measurable_id.prodMk (R.measurable_st k j.castSucc))
  exact h2

end measurability

/-- Transfer along a conditional law: `∫ Z 1_E = ∫ Z p` if `E[1_E | m] = p` and `Z` is a bounded
`m`-measurable function. -/
lemma transfer [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet[mΩ] E) {p : Ω → ℝ}
    (hcond : μ[E.indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ] p) {Z : Ω → ℝ}
    (hZ : Measurable[m] Z) (c : ℝ) (hZb : ∀ ω, |Z ω| ≤ c) :
    ∫ ω, Z ω * E.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω, Z ω * p ω ∂μ := by
  rw [integral_mul_condExp hm hZ.stronglyMeasurable c (fun ω => by rw [Real.norm_eq_abs]; exact hZb ω)
    ((integrable_const (1 : ℝ)).indicator hE)]
  apply integral_congr_ae
  filter_upwards [hcond] with ω hω
  rw [hω]

lemma bdd_integrable [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) (c : ℝ)
    (hb : ∀ ω, |g ω| ≤ c) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable c (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact hb ω)

/-- One step of the telescoping: `E[Y D_j(s_j)] = E[Y e_j(s_j)] + E[Y D_{j+1}(s_{j+1})]`. -/
lemma tele_step [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (k : ℕ) {Y : Ω → ℝ} (hY : Measurable[Gk R k] Y) (hYb : ∀ ω, |Y ω| ≤ 1) (j : Fin τ) :
    ∫ ω, Y ω * Dk R k j ω (R.st k j.castSucc ω) ∂μ
      = ∫ ω, Y ω * R.bellmanErr k j ω ∂μ
        + ∫ ω, Y ω * Dk R k ((j : ℕ) + 1) ω (R.st k j.succ ω) ∂μ := by
  have hYm : Measurable Y := hY.mono (Gk_le R hsel k) le_rfl
  have hG' := Gk_le_pre R k j
  have hpre := pre_le R hsel k j
  -- transition step
  have htrans : ∀ s', ∫ ω, (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
        {ω | R.st k j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω ∂μ
      = ∫ ω, (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
        F.P (R.Mstar ω) (R.st k j.castSucc ω) (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s' ∂μ := by
    intro s'
    apply transfer hpre (R.measurable_st k j.succ (measurableSet_singleton s')) (R.transition k j s')
      (c := τ)
    · exact (hY.mul (Dk_meas_G R hsel k _ s')).mono hG' le_rfl
    · intro ω
      rw [abs_mul]
      calc |Y ω| * |Dk R k ((j : ℕ) + 1) ω s'| ≤ 1 * τ :=
            mul_le_mul (hYb ω) (Dk_abs R k _ ω s') (abs_nonneg _) zero_le_one
        _ = τ := one_mul _
  have hPmeas : ∀ s', Measurable fun ω =>
      F.P (R.Mstar ω) (R.st k j.castSucc ω) (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s' := by
    intro s'
    have ha : Measurable fun ω => sel (R.Msamp k ω) (R.st k j.castSucc ω) j :=
      measurable_sel_apply hsel (R.measurable_Msamp k) (R.measurable_st k j.castSucc) j
    have h : Measurable fun p : Θ × (Fin S × Fin A) => F.P p.1 p.2.1 p.2.2 s' :=
      measurable_from_prod_countable_left fun sa => F.P_measurable sa.1 sa.2 s'
    exact h.comp (R.measurable_Mstar.prodMk ((R.measurable_st k j.castSucc).prodMk ha))
  have hPb : ∀ s' ω, |F.P (R.Mstar ω) (R.st k j.castSucc ω)
      (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s'| ≤ 1 := by
    intro s' ω
    have hk := F.P_kernel (R.Mstar ω) (R.st k j.castSucc ω)
      (sel (R.Msamp k ω) (R.st k j.castSucc ω) j)
    rw [abs_le]; constructor
    · linarith [hk.1 s']
    · rw [← hk.2]
      exact Finset.single_le_sum (fun i _ => hk.1 i) (Finset.mem_univ s')
  -- pointwise identities
  have hpt1 : ∀ ω, Y ω * Dk R k j ω (R.st k j.castSucc ω)
      = Y ω * R.bellmanErr k j ω + ∑ s', (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
        F.P (R.Mstar ω) (R.st k j.castSucc ω) (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s' := by
    intro ω
    rw [Dk_step R k j ω (R.st k j.castSucc ω), bellmanErr_eq, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro s' _; ring
  have hpt2 : ∀ ω, Y ω * Dk R k ((j : ℕ) + 1) ω (R.st k j.succ ω)
      = ∑ s', (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
        {ω | R.st k j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [Set.indicator, Set.mem_setOf_eq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  have hint1 : ∀ s', Integrable (fun ω => (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
      F.P (R.Mstar ω) (R.st k j.castSucc ω) (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s') μ := by
    intro s'
    apply bdd_integrable ((hYm.mul (Dk_meas R hsel k _ s')).mul (hPmeas s')) (τ : ℝ)
    intro ω
    simp only [Pi.mul_apply]
    rw [abs_mul, abs_mul]
    calc |Y ω| * |Dk R k ((j : ℕ) + 1) ω s'| * |F.P (R.Mstar ω) (R.st k j.castSucc ω)
          (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s'| ≤ 1 * τ * 1 := by
          apply mul_le_mul (mul_le_mul (hYb ω) (Dk_abs R k _ ω s') (abs_nonneg _) zero_le_one)
            (hPb s' ω) (abs_nonneg _) (by positivity)
      _ = τ := by ring
  have hint2 : ∀ s', Integrable (fun ω => (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
      {ω | R.st k j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω) μ := by
    intro s'
    apply bdd_integrable ((hYm.mul (Dk_meas R hsel k _ s')).mul
      (measurable_const.indicator (R.measurable_st k j.succ (measurableSet_singleton s')))) (τ : ℝ)
    intro ω
    simp only [Pi.mul_apply]
    rw [abs_mul, abs_mul]
    have hi : |{ω | R.st k j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
      simp only [Set.indicator]; split_ifs <;> simp
    calc |Y ω| * |Dk R k ((j : ℕ) + 1) ω s'| * |{ω | R.st k j.succ ω = s'}.indicator
          (fun _ => (1 : ℝ)) ω| ≤ 1 * τ * 1 := by
          apply mul_le_mul (mul_le_mul (hYb ω) (Dk_abs R k _ ω s') (abs_nonneg _) zero_le_one)
            hi (abs_nonneg _) (by positivity)
      _ = τ := by ring
  have hintE : Integrable (fun ω => Y ω * R.bellmanErr k j ω) μ := by
    apply bdd_integrable (hYm.mul (bellmanErr_meas R hsel k j)) ((τ : ℝ) + 1)
    intro ω; simp only [Pi.mul_apply]; rw [abs_mul, bellmanErr_eq]
    calc |Y ω| * |Ek R k j ω (R.st k j.castSucc ω)| ≤ 1 * (τ + 1) :=
          mul_le_mul (hYb ω) (Ek_abs R k j ω _) (abs_nonneg _) zero_le_one
      _ = τ + 1 := one_mul _
  simp_rw [hpt1, hpt2]
  rw [integral_add hintE (integrable_finset_sum _ fun s' _ => hint1 s'),
    integral_finset_sum _ fun s' _ => hint1 s', integral_finset_sum _ fun s' _ => hint2 s']
  congr 1
  apply Finset.sum_congr rfl; intro s' _
  exact (htrans s').symm


lemma Δtilde_eq (R : PSRLRun F ρ f sel μ) (k : ℕ) (ω : Ω) :
    R.Δtilde k ω = ∑ s, ρ s * Dk R k 0 ω s := rfl

/-- The telescoping identity, unconditional form of (6): for bounded `G_k`-measurable `Y`,
`E[Y Δ̃_k] = E[Y ∑_j e_j(s_{k,j})]`. -/
lemma tele [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (k : ℕ) {Y : Ω → ℝ} (hY : Measurable[Gk R k] Y) (hYb : ∀ ω, |Y ω| ≤ 1) :
    ∫ ω, Y ω * R.Δtilde k ω ∂μ = ∫ ω, Y ω * ∑ j : Fin τ, R.bellmanErr k j ω ∂μ := by
  have hYm : Measurable Y := hY.mono (Gk_le R hsel k) le_rfl
  have hGle := Gk_le R hsel k
  -- reset step
  have hreset : ∫ ω, Y ω * R.Δtilde k ω ∂μ = ∫ ω, Y ω * Dk R k 0 ω (R.st k 0 ω) ∂μ := by
    have hint1 : ∀ s, Integrable (fun ω => (Y ω * Dk R k 0 ω s) *
        {ω | R.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) ω) μ := by
      intro s
      apply bdd_integrable ((hYm.mul (Dk_meas R hsel k _ s)).mul
        (measurable_const.indicator (R.measurable_st k 0 (measurableSet_singleton s)))) (τ : ℝ)
      intro ω
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul]
      have hi : |{ω | R.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
        simp only [Set.indicator]; split_ifs <;> simp
      calc |Y ω| * |Dk R k 0 ω s| * |{ω | R.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) ω|
          ≤ 1 * τ * 1 := by
            apply mul_le_mul (mul_le_mul (hYb ω) (Dk_abs R k _ ω s) (abs_nonneg _) zero_le_one)
              hi (abs_nonneg _) (by positivity)
        _ = τ := by ring
    have hint2 : ∀ s, Integrable (fun ω => (Y ω * Dk R k 0 ω s) * ρ s) μ := by
      intro s
      exact ((bdd_integrable (hYm.mul (Dk_meas R hsel k _ s)) (τ : ℝ) (fun ω => by
        simp only [Pi.mul_apply]; rw [abs_mul]
        calc |Y ω| * |Dk R k 0 ω s| ≤ 1 * τ :=
              mul_le_mul (hYb ω) (Dk_abs R k _ ω s) (abs_nonneg _) zero_le_one
          _ = τ := one_mul _)).mul_const (ρ s))
    have hpt1 : ∀ ω, Y ω * R.Δtilde k ω = ∑ s, (Y ω * Dk R k 0 ω s) * ρ s := by
      intro ω; rw [Δtilde_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    have hpt2 : ∀ ω, Y ω * Dk R k 0 ω (R.st k 0 ω)
        = ∑ s, (Y ω * Dk R k 0 ω s) * {ω | R.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      simp only [Set.indicator, Set.mem_setOf_eq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]; simp
    simp_rw [hpt1, hpt2]
    rw [integral_finset_sum _ fun s _ => hint1 s, integral_finset_sum _ fun s _ => hint2 s]
    apply Finset.sum_congr rfl; intro s _
    symm
    exact transfer hGle (R.measurable_st k 0 (measurableSet_singleton s)) (R.reset k s)
      (hY.mul (Dk_meas_G R hsel k 0 s)) (τ : ℝ) (fun ω => by
        rw [abs_mul]
        calc |Y ω| * |Dk R k 0 ω s| ≤ 1 * τ :=
              mul_le_mul (hYb ω) (Dk_abs R k _ ω s) (abs_nonneg _) zero_le_one
          _ = τ := one_mul _)
  -- telescoping
  set g : ℕ → ℝ := fun i => if h : i ≤ τ then
      ∫ ω, Y ω * Dk R k i ω (R.st k ⟨i, Nat.lt_succ_of_le h⟩ ω) ∂μ else 0 with hg
  have hstep : ∀ j : Fin τ, ∫ ω, Y ω * R.bellmanErr k j ω ∂μ = g j - g (j + 1) := by
    intro j
    have h1 : (j : ℕ) ≤ τ := j.isLt.le
    have h2 : (j : ℕ) + 1 ≤ τ := j.isLt
    simp only [hg, dif_pos h1, dif_pos h2]
    have e1 : (⟨(j : ℕ), Nat.lt_succ_of_le h1⟩ : Fin (τ + 1)) = j.castSucc := rfl
    have e2 : (⟨(j : ℕ) + 1, Nat.lt_succ_of_le h2⟩ : Fin (τ + 1)) = j.succ := rfl
    rw [e1, e2, tele_step R hsel k hY hYb j]
    ring
  have hgτ : g τ = 0 := by
    simp only [hg, dif_pos le_rfl, Dk_tau, mul_zero, integral_zero]
  have hint3 : ∀ j : Fin τ, Integrable (fun ω => Y ω * R.bellmanErr k j ω) μ := by
    intro j
    apply bdd_integrable (hYm.mul (bellmanErr_meas R hsel k j)) ((τ : ℝ) + 1)
    intro ω; simp only [Pi.mul_apply]; rw [abs_mul, bellmanErr_eq]
    calc |Y ω| * |Ek R k j ω (R.st k j.castSucc ω)| ≤ 1 * (τ + 1) :=
          mul_le_mul (hYb ω) (Ek_abs R k j ω _) (abs_nonneg _) zero_le_one
      _ = τ + 1 := one_mul _
  rw [hreset]
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ fun j _ => hint3 j]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun i => g i - g (i + 1)) τ, Finset.sum_range_sub', hgτ, sub_zero]
  simp only [hg, dif_pos (Nat.zero_le τ)]
  rfl

end PosteriorSamplingRL.Regret.AuxTele
namespace PosteriorSamplingRL.Regret.AuxConf

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

/-- Visit count of `(s,a)` read off a history. -/
noncomputable def cntH {k : ℕ} (h : Hist S A τ k) (s : Fin S) (a : Fin A) : ℝ :=
  ∑ l : Fin k, ∑ j : Fin τ, if (h l).1 j.castSucc = s ∧ (h l).2.1 j = a then 1 else 0

/-- Transition count `(s,a) → s'` read off a history. -/
noncomputable def trH {k : ℕ} (h : Hist S A τ k) (s : Fin S) (a : Fin A) (s' : Fin S) : ℝ :=
  ∑ l : Fin k, ∑ j : Fin τ,
    if ((h l).1 j.castSucc = s ∧ (h l).2.1 j = a) ∧ (h l).1 j.succ = s' then 1 else 0

/-- Reward sum at `(s,a)` read off a history. -/
noncomputable def rsH {k : ℕ} (h : Hist S A τ k) (s : Fin S) (a : Fin A) : ℝ :=
  ∑ l : Fin k, ∑ j : Fin τ, if (h l).1 j.castSucc = s ∧ (h l).2.1 j = a then (h l).2.2 j else 0

noncomputable def βH (m : ℕ) {k : ℕ} (h : Hist S A τ k) (s : Fin S) (a : Fin A) : ℝ :=
  Real.sqrt (14 * (S : ℝ) * Real.log (2 * (S : ℝ) * A * m * ((k : ℝ) * τ + 1))
    / max 1 (cntH h s a))

def InConfH (F : MDPFamily S A Θ) (m : ℕ) {k : ℕ} (θ : Θ) (h : Hist S A τ k) : Prop :=
  ∀ s a, ∑ s', |trH h s a s' / cntH h s a - F.P θ s a s'| ≤ βH m h s a ∧
    |rsH h s a / cntH h s a - meanReward F θ s a| ≤ βH m h s a

lemma meas_disc {k : ℕ} (l : Fin k) (j : Fin τ) :
    Measurable fun h : Hist S A τ k => ((h l).1 j.castSucc, (h l).2.1 j) :=
  ((measurable_pi_apply j.castSucc).comp (measurable_fst.comp (measurable_pi_apply l))).prodMk
    ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_pi_apply l))))

lemma meas_next {k : ℕ} (l : Fin k) (j : Fin τ) :
    Measurable fun h : Hist S A τ k => (h l).1 j.succ :=
  (measurable_pi_apply j.succ).comp (measurable_fst.comp (measurable_pi_apply l))

lemma meas_rew {k : ℕ} (l : Fin k) (j : Fin τ) :
    Measurable fun h : Hist S A τ k => (h l).2.2 j :=
  (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply l)))

lemma measurable_cntH {k : ℕ} (s : Fin S) (a : Fin A) :
    Measurable fun h : Hist S A τ k => cntH h s a := by
  unfold cntH
  refine Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun j _ => ?_
  have hs : MeasurableSet {h : Hist S A τ k | (h l).1 j.castSucc = s ∧ (h l).2.1 j = a} := by
    have := (meas_disc l j) (measurableSet_singleton (s, a))
    convert this using 1
    ext h; simp [Prod.ext_iff]
  exact Measurable.ite hs measurable_const measurable_const

lemma measurable_trH {k : ℕ} (s : Fin S) (a : Fin A) (s' : Fin S) :
    Measurable fun h : Hist S A τ k => trH h s a s' := by
  unfold trH
  refine Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun j _ => ?_
  have hs : MeasurableSet {h : Hist S A τ k |
      ((h l).1 j.castSucc = s ∧ (h l).2.1 j = a) ∧ (h l).1 j.succ = s'} := by
    have h1 := (meas_disc l j) (measurableSet_singleton (s, a))
    have h2 := (meas_next (S := S) (A := A) l j) (measurableSet_singleton s')
    convert h1.inter h2 using 1
    ext h; simp [Prod.ext_iff]
  exact Measurable.ite hs measurable_const measurable_const

lemma measurable_rsH {k : ℕ} (s : Fin S) (a : Fin A) :
    Measurable fun h : Hist S A τ k => rsH h s a := by
  unfold rsH
  refine Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun j _ => ?_
  have hs : MeasurableSet {h : Hist S A τ k | (h l).1 j.castSucc = s ∧ (h l).2.1 j = a} := by
    have := (meas_disc l j) (measurableSet_singleton (s, a))
    convert this using 1
    ext h; simp [Prod.ext_iff]
  exact Measurable.ite hs (meas_rew l j) measurable_const

lemma measurable_βH (m : ℕ) {k : ℕ} (s : Fin S) (a : Fin A) :
    Measurable fun h : Hist S A τ k => βH m h s a := by
  unfold βH
  exact (measurable_const.div (measurable_const.max (measurable_cntH s a))).sqrt

lemma measurableSet_InConfH (F : MDPFamily S A Θ) (m k : ℕ) :
    MeasurableSet {p : Θ × Hist S A τ k | InConfH F m p.1 p.2} := by
  unfold InConfH
  simp only [Set.setOf_forall, Set.setOf_and]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun a => ?_
  refine MeasurableSet.inter ?_ ?_
  · apply measurableSet_le
    · refine Finset.measurable_sum _ fun s' _ => ?_
      exact (((measurable_trH s a s').comp measurable_snd).div
        ((measurable_cntH s a).comp measurable_snd) |>.sub
        ((F.P_measurable s a s').comp measurable_fst)).abs
    · exact (measurable_βH m s a).comp measurable_snd
  · apply measurableSet_le
    · exact (((measurable_rsH s a).comp measurable_snd).div
        ((measurable_cntH s a).comp measurable_snd) |>.sub
        ((measurable_meanReward F s a).comp measurable_fst)).abs
    · exact (measurable_βH m s a).comp measurable_snd

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

lemma count_eq (R : PSRLRun F ρ f sel μ) (k : ℕ) (s : Fin S) (a : Fin A) (ω : Ω) :
    (R.count k s a ω : ℝ) = cntH (R.hist k ω) s a := by
  unfold PSRLRun.count visitCount cntH
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product, ← Fin.sum_univ_eq_sum_range
    (fun l => ∑ j : Fin τ, if R.visits ω l j = (s, a) then (1 : ℝ) else 0) k]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro j _
  simp only [PSRLRun.visits, PSRLRun.act, Prod.ext_iff]
  rfl

lemma transCount_eq (R : PSRLRun F ρ f sel μ) (k : ℕ) (s : Fin S) (a : Fin A) (s' : Fin S)
    (ω : Ω) : (R.transCount k s a s' ω : ℝ) = trH (R.hist k ω) s a s' := by
  unfold PSRLRun.transCount trH
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product, ← Fin.sum_univ_eq_sum_range
    (fun l => ∑ j : Fin τ, if R.visits ω l j = (s, a) ∧ R.st l j.succ ω = s' then (1 : ℝ)
      else 0) k]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro j _
  simp only [PSRLRun.visits, PSRLRun.act, Prod.ext_iff]
  rfl

lemma rewardSum_eq (R : PSRLRun F ρ f sel μ) (k : ℕ) (s : Fin S) (a : Fin A) (ω : Ω) :
    R.rewardSum k s a ω = rsH (R.hist k ω) s a := by
  unfold PSRLRun.rewardSum rsH
  rw [Finset.sum_filter, Finset.sum_product, ← Fin.sum_univ_eq_sum_range
    (fun l => ∑ j : Fin τ, if R.visits ω l j = (s, a) then R.rw l j ω else 0) k]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro j _
  simp only [PSRLRun.visits, PSRLRun.act, Prod.ext_iff]
  rfl

lemma β_eq (R : PSRLRun F ρ f sel μ) (m k : ℕ) (s : Fin S) (a : Fin A) (ω : Ω) :
    R.β m k s a ω = βH m (R.hist k ω) s a := by
  unfold PSRLRun.β βH; rw [count_eq]

lemma InConf_iff (R : PSRLRun F ρ f sel μ) (m k : ℕ) (θ : Θ) (ω : Ω) :
    R.InConf m k θ ω ↔ InConfH F m θ (R.hist k ω) := by
  unfold PSRLRun.InConf InConfH PSRLRun.Phat PSRLRun.Rhat
  simp only [β_eq, count_eq, transCount_eq, rewardSum_eq]

end PosteriorSamplingRL.Regret.AuxConf
namespace PosteriorSamplingRL.Regret.AuxConc

open PosteriorSamplingRL.Regret

lemma bern_integral (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : ℝ → ℝ) :
    ∫ x, g x ∂(ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac 1)
      = (1 - p) * g 0 + p * g 1 := by
  have i0 : Integrable g (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have i1 : Integrable g (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure i0 i1, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0]
  simp [smul_eq_mul]

/-- Hoeffding's lemma for a Bernoulli variable: `e^{-tp}(1 + (e^t - 1)p) ≤ e^{t²/8}`. -/
lemma hoeffding_bernoulli (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (-t * p) * (1 + (Real.exp t - 1) * p) ≤ Real.exp (t ^ 2 / 8) := by
  set ν : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1
    with hν
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    simp only [hν, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]; simp
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := ν)
    (X := fun x => x - p) (a := -p) (b := 1 - p) (by fun_prop) ?_ ?_
  · have := hsub.mgf_le t
    unfold ProbabilityTheory.mgf at this
    rw [hν, bern_integral p hp0 hp1] at this
    have e : (((‖(1 - p) - -p‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
      rw [show (1 - p) - -p = (1 : ℝ) by ring]; simp; norm_num
    rw [e] at this
    calc Real.exp (-t * p) * (1 + (Real.exp t - 1) * p)
        = (1 - p) * Real.exp (t * (0 - p)) + p * Real.exp (t * (1 - p)) := by
          rw [show t * (1 - p) = t + -t * p by ring, Real.exp_add,
            show t * (0 - p) = -t * p by ring]; ring
      _ ≤ Real.exp (1 / 4 * t ^ 2 / 2) := this
      _ = Real.exp (t ^ 2 / 8) := by ring_nf
  · rw [hν, ae_add_measure_iff]
    have hm : MeasurableSet {x : ℝ | x - p ∈ Set.Icc (-p) (1 - p)} :=
      measurableSet_Icc.preimage (by fun_prop)
    constructor
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_iff hm]; simp
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_iff hm]; simp
  · rw [hν, bern_integral p hp0 hp1]; ring

lemma exp_convex_le (t z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (t * z) ≤ 1 + (Real.exp t - 1) * z := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hz1) hz0
    (by ring : (1 - z) + z = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  calc Real.exp (t * z) = Real.exp (z * t) := by rw [mul_comm]
    _ ≤ 1 - z + z * Real.exp t := h
    _ = 1 + (Real.exp t - 1) * z := by ring

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- One step of the exponential supermartingale. -/
lemma step_bound [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {Z p v : Ω → ℝ}
    (hZm : Measurable[mΩ] Z) (hZ : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) (hp : Measurable[G] p)
    (hp01 : ∀ ω, 0 ≤ p ω ∧ p ω ≤ 1) (hv : Measurable[G] v) (hv01 : ∀ ω, v ω = 0 ∨ v ω = 1)
    (htr : ∀ Y : Ω → ℝ, Measurable[G] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * Z ω ∂μ = ∫ ω, Y ω * p ω ∂μ)
    (t : ℝ) {Y : Ω → ℝ} (hY : Measurable[G] Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hYC : ∃ C, ∀ ω, Y ω ≤ C) :
    ∫ ω, Y ω * Real.exp (v ω * (t * (Z ω - p ω) - t ^ 2 / 8)) ∂μ ≤ ∫ ω, Y ω ∂μ := by
  obtain ⟨C, hC⟩ := hYC
  have hYm : Measurable[mΩ] Y := hY.mono hG le_rfl
  have hpm : Measurable[mΩ] p := hp.mono hG le_rfl
  have hvm : Measurable[mΩ] v := hv.mono hG le_rfl
  set q : Ω → ℝ := fun ω => Real.exp (-t * p ω - t ^ 2 / 8) with hq
  have hqG : Measurable[G] q := (measurable_const.mul hp |>.sub measurable_const).exp
  have hqm : Measurable[mΩ] q := hqG.mono hG le_rfl
  have hq0 : ∀ ω, 0 ≤ q ω := fun ω => (Real.exp_pos _).le
  have hqb : ∀ ω, q ω ≤ Real.exp (|t|) := by
    intro ω; apply Real.exp_le_exp.mpr
    have := hp01 ω
    have : -t * p ω ≤ |t| := by
      calc -t * p ω ≤ |(-t) * p ω| := le_abs_self _
        _ = |t| * |p ω| := by rw [abs_mul, abs_neg]
        _ ≤ |t| * 1 := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [abs_le]; constructor <;> linarith
        _ = |t| := mul_one _
    nlinarith [sq_nonneg t]
  have hv0 : ∀ ω, 0 ≤ v ω := fun ω => by rcases hv01 ω with h | h <;> simp [h]
  have hv1 : ∀ ω, v ω ≤ 1 := fun ω => by rcases hv01 ω with h | h <;> simp [h]
  -- pointwise bound
  set U : Ω → ℝ := fun ω => (1 - v ω) + v ω * q ω * (1 + (Real.exp t - 1) * Z ω) with hU
  have hpt : ∀ ω, Y ω * Real.exp (v ω * (t * (Z ω - p ω) - t ^ 2 / 8)) ≤ Y ω * U ω := by
    intro ω
    apply mul_le_mul_of_nonneg_left _ (hY0 ω)
    rcases hv01 ω with h | h
    · simp [hU, h]
    · simp only [hU, h, one_mul, sub_self, zero_add, hq]
      rw [show t * (Z ω - p ω) - t ^ 2 / 8 = (-t * p ω - t ^ 2 / 8) + t * Z ω by ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_convex_le t (Z ω) (hZ ω).1 (hZ ω).2)
        (Real.exp_pos _).le
  -- bounds for integrability
  have hYb : ∀ ω, |Y ω| ≤ C := fun ω => by rw [abs_of_nonneg (hY0 ω)]; exact hC ω
  have hint_lhs : Integrable (fun ω => Y ω * Real.exp (v ω * (t * (Z ω - p ω) - t ^ 2 / 8))) μ := by
    refine Integrable.of_bound ?_ (C * Real.exp (|t| + |t| + t ^ 2 / 8)) ?_
    · exact (hYm.mul (hvm.mul ((measurable_const.mul (hZm.sub hpm)).sub
        measurable_const)).exp).aestronglyMeasurable
    · apply ae_of_all; intro ω
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      apply mul_le_mul (hYb ω) _ (Real.exp_pos _).le (le_trans (abs_nonneg _) (hYb ω))
      apply Real.exp_le_exp.mpr
      have hZp : |Z ω - p ω| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hZ ω).1, (hZ ω).2, (hp01 ω).1, (hp01 ω).2]
      have h1 : t * (Z ω - p ω) ≤ |t| := by
        calc t * (Z ω - p ω) ≤ |t * (Z ω - p ω)| := le_abs_self _
          _ = |t| * |Z ω - p ω| := abs_mul _ _
          _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hZp (abs_nonneg _)
          _ = |t| := mul_one _
      have h2 : -(t * (Z ω - p ω)) ≤ |t| := by
        calc -(t * (Z ω - p ω)) ≤ |t * (Z ω - p ω)| := neg_le_abs _
          _ = |t| * |Z ω - p ω| := abs_mul _ _
          _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hZp (abs_nonneg _)
          _ = |t| := mul_one _
      rcases hv01 ω with h | h
      · simp only [h, zero_mul]; positivity
      · simp only [h, one_mul]; nlinarith [abs_nonneg t, sq_nonneg t]
  have hW : Measurable[G] (fun ω => Y ω * v ω * q ω) := (hY.mul hv).mul hqG
  have hWb : ∀ ω, |Y ω * v ω * q ω| ≤ C * Real.exp (|t|) := by
    intro ω
    rw [abs_mul, abs_mul, abs_of_nonneg (hv0 ω), abs_of_nonneg (hq0 ω)]
    calc |Y ω| * v ω * q ω ≤ C * 1 * Real.exp (|t|) := by
          apply mul_le_mul (mul_le_mul (hYb ω) (hv1 ω) (hv0 ω) (le_trans (abs_nonneg _) (hYb ω)))
            (hqb ω) (hq0 ω) (by have := le_trans (abs_nonneg _) (hYb ω); positivity)
      _ = C * Real.exp (|t|) := by ring
  have hWint : ∀ g : Ω → ℝ, Measurable[mΩ] g → (∀ ω, |g ω| ≤ 1) →
      Integrable (fun ω => Y ω * v ω * q ω * g ω) μ := by
    intro g hg hgb
    refine Integrable.of_bound ?_ (C * Real.exp (|t|)) ?_
    · exact ((hW.mono hG le_rfl).mul hg).aestronglyMeasurable
    · apply ae_of_all; intro ω
      rw [Real.norm_eq_abs, abs_mul]
      calc |Y ω * v ω * q ω| * |g ω| ≤ C * Real.exp (|t|) * 1 :=
            mul_le_mul (hWb ω) (hgb ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hWb ω))
        _ = _ := mul_one _
  have hYint : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hYb ω)
  have hint_a : Integrable (fun ω => Y ω * (1 - v ω) + Y ω * v ω * q ω) μ := by
    have h1 : Integrable (fun ω => Y ω * (1 - v ω)) μ := by
      refine Integrable.of_bound (hYm.mul (measurable_const.sub hvm)).aestronglyMeasurable C ?_
      apply ae_of_all; intro ω
      rw [Real.norm_eq_abs, abs_mul]
      calc |Y ω| * |1 - v ω| ≤ C * 1 := by
            apply mul_le_mul (hYb ω) _ (abs_nonneg _) (le_trans (abs_nonneg _) (hYb ω))
            rw [abs_le]; constructor <;> linarith [hv0 ω, hv1 ω]
        _ = C := mul_one _
    have h2 := hWint (fun _ => 1) measurable_const (fun _ => by simp)
    simp only [mul_one] at h2
    exact h1.add h2
  have hZint := hWint Z hZm (fun ω => by rw [abs_le]; constructor <;> linarith [(hZ ω).1, (hZ ω).2])
  have hpint := hWint p hpm (fun ω => by
    rw [abs_le]; constructor <;> linarith [(hp01 ω).1, (hp01 ω).2])
  have hsplitU : ∀ ω, Y ω * U ω = (Y ω * (1 - v ω) + Y ω * v ω * q ω)
      + (Real.exp t - 1) * (Y ω * v ω * q ω * Z ω) := by
    intro ω; simp only [hU]; ring
  have htr' : ∫ ω, Y ω * v ω * q ω * Z ω ∂μ = ∫ ω, Y ω * v ω * q ω * p ω ∂μ :=
    htr _ hW ⟨_, hWb⟩
  calc ∫ ω, Y ω * Real.exp (v ω * (t * (Z ω - p ω) - t ^ 2 / 8)) ∂μ
      ≤ ∫ ω, Y ω * U ω ∂μ := by
        apply integral_mono hint_lhs _ hpt
        simp_rw [hsplitU]; exact hint_a.add (hZint.const_mul _)
    _ = ∫ ω, (Y ω * (1 - v ω) + Y ω * v ω * q ω) ∂μ
        + (Real.exp t - 1) * ∫ ω, Y ω * v ω * q ω * Z ω ∂μ := by
        simp_rw [hsplitU]; rw [integral_add hint_a (hZint.const_mul _), integral_const_mul]
    _ = ∫ ω, (Y ω * (1 - v ω) + Y ω * v ω * q ω) ∂μ
        + (Real.exp t - 1) * ∫ ω, Y ω * v ω * q ω * p ω ∂μ := by rw [htr']
    _ = ∫ ω, (Y ω * (1 - v ω) + Y ω * v ω * (q ω * (1 + (Real.exp t - 1) * p ω))) ∂μ := by
        rw [← integral_const_mul, ← integral_add hint_a (hpint.const_mul _)]
        congr 1; funext ω; ring
    _ ≤ ∫ ω, Y ω ∂μ := by
        apply integral_mono _ hYint
        · intro ω
          have hh : q ω * (1 + (Real.exp t - 1) * p ω) ≤ 1 := by
            have := hoeffding_bernoulli (p ω) t (hp01 ω).1 (hp01 ω).2
            simp only [hq]
            rw [show -t * p ω - t ^ 2 / 8 = -t * p ω + -(t ^ 2 / 8) by ring, Real.exp_add]
            have e1 : Real.exp (-(t ^ 2 / 8)) * Real.exp (t ^ 2 / 8) = 1 := by
              rw [← Real.exp_add]; simp
            have hpos := Real.exp_pos (-(t ^ 2 / 8))
            nlinarith
          have := mul_le_mul_of_nonneg_left hh (mul_nonneg (hY0 ω) (hv0 ω))
          nlinarith [hY0 ω]
        · have := hint_a.add (hpint.const_mul (Real.exp t - 1))
          refine this.congr (ae_of_all _ fun ω => ?_)
          simp only [Pi.add_apply]; ring

/-- Partial sums in lexicographic order. -/
noncomputable def psum {τ : ℕ} (D : ℕ → Fin τ → Ω → ℝ) (l J : ℕ) (ω : Ω) : ℝ :=
  ∑ l' ∈ Finset.range l, ∑ j : Fin τ, D l' j ω
    + ∑ j ∈ (Finset.univ : Finset (Fin τ)).filter (fun j : Fin τ => j.val < J), D l j ω

lemma psum_zero {τ : ℕ} (D : ℕ → Fin τ → Ω → ℝ) (l : ℕ) (ω : Ω) :
    psum D l 0 ω = ∑ l' ∈ Finset.range l, ∑ j : Fin τ, D l' j ω := by
  simp [psum]

lemma psum_tau {τ : ℕ} (D : ℕ → Fin τ → Ω → ℝ) (l : ℕ) (ω : Ω) :
    psum D l τ ω = psum D (l + 1) 0 ω := by
  rw [psum_zero, Finset.sum_range_succ, psum]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j; simp [j.isLt]

lemma psum_succ {τ : ℕ} (D : ℕ → Fin τ → Ω → ℝ) (l J : ℕ) (hJ : J < τ) (ω : Ω) :
    psum D l (J + 1) ω = psum D l J ω + D l ⟨J, hJ⟩ ω := by
  unfold psum
  rw [add_assoc]; congr 1
  have : (Finset.univ : Finset (Fin τ)).filter (fun j : Fin τ => j.val < J + 1)
      = insert ⟨J, hJ⟩ ((Finset.univ : Finset (Fin τ)).filter (fun j : Fin τ => j.val < J)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (h | h)
      · rw [h]; exact Nat.lt_succ_self J
      · omega
  rw [this, Finset.sum_insert (by simp)]
  ring

/-- The exponential supermartingale bound, in abstract form. -/
lemma exp_sum_le_one [IsProbabilityMeasure μ] (K τ : ℕ) (G : ℕ → Fin τ → MeasurableSpace Ω)
    (hG : ∀ l j, G l j ≤ mΩ) (D : ℕ → Fin τ → Ω → ℝ) (c : ℝ)
    (hDb : ∀ l j ω, |D l j ω| ≤ c)
    (hprev : ∀ l j l' j', (l' < l ∨ (l' = l ∧ j' < j)) → Measurable[G l j] (D l' j'))
    (hstep : ∀ l j (Y : Ω → ℝ), Measurable[G l j] Y → (∀ ω, 0 ≤ Y ω) → (∃ C, ∀ ω, Y ω ≤ C) →
      ∫ ω, Y ω * Real.exp (D l j ω) ∂μ ≤ ∫ ω, Y ω ∂μ) :
    ∫ ω, Real.exp (∑ l ∈ Finset.range K, ∑ j : Fin τ, D l j ω) ∂μ ≤ 1 := by
  have hc : ∀ l j ω, D l j ω ≤ c := fun l j ω => (le_abs_self _).trans (hDb l j ω)
  -- boundedness of partial sums
  have hbdd : ∀ l J ω, psum D l J ω ≤ (l * τ + τ) * |c| := by
    intro l J ω
    unfold psum
    have h1 : ∑ l' ∈ Finset.range l, ∑ j : Fin τ, D l' j ω ≤ l * τ * |c| := by
      calc ∑ l' ∈ Finset.range l, ∑ j : Fin τ, D l' j ω
          ≤ ∑ l' ∈ Finset.range l, ∑ j : Fin τ, |c| := by
            gcongr with l' _ j _; exact (hc l' j ω).trans (le_abs_self c)
        _ = l * τ * |c| := by simp; ring
    have h2 : ∑ j ∈ (Finset.univ : Finset (Fin τ)).filter (fun j : Fin τ => j.val < J), D l j ω
        ≤ τ * |c| := by
      calc ∑ j ∈ (Finset.univ : Finset (Fin τ)).filter (fun j : Fin τ => j.val < J), D l j ω
          ≤ ∑ j ∈ (Finset.univ : Finset (Fin τ)).filter (fun j : Fin τ => j.val < J), |c| := by
            gcongr with j _; exact (hc l j ω).trans (le_abs_self c)
        _ ≤ ∑ _j : Fin τ, |c| := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro _ _ _; exact abs_nonneg c
        _ = τ * |c| := by simp
    nlinarith
  have hmeas : ∀ l (J : ℕ) (hJ : J < τ), Measurable[G l ⟨J, hJ⟩] (psum D l J) := by
    intro l J hJ
    unfold psum
    refine Measurable.add ?_ ?_
    · exact Finset.measurable_sum _ fun l' hl' => Finset.measurable_sum _ fun j _ =>
        hprev l ⟨J, hJ⟩ l' j (Or.inl (Finset.mem_range.mp hl'))
    · exact Finset.measurable_sum _ fun j hj => hprev l ⟨J, hJ⟩ l j
        (Or.inr ⟨rfl, Fin.lt_iff_val_lt_val.mpr (by simpa using hj)⟩)
  have key : ∀ l, ∀ J ≤ τ, ∫ ω, Real.exp (psum D l J ω) ∂μ ≤ 1 := by
    intro l
    induction l with
    | zero =>
      intro J hJ
      induction J with
      | zero => simp [psum]
      | succ J ih =>
        have hJ' : J < τ := hJ
        simp_rw [psum_succ D 0 J hJ', Real.exp_add]
        exact (hstep 0 ⟨J, hJ'⟩ _ (hmeas 0 J hJ').exp (fun ω => (Real.exp_pos _).le)
          ⟨_, fun ω => Real.exp_le_exp.mpr (hbdd 0 J ω)⟩).trans (ih hJ'.le)
    | succ l ihl =>
      intro J hJ
      induction J with
      | zero =>
        simp_rw [← psum_tau]; exact ihl τ le_rfl
      | succ J ih =>
        have hJ' : J < τ := hJ
        simp_rw [psum_succ D (l + 1) J hJ', Real.exp_add]
        exact (hstep (l + 1) ⟨J, hJ'⟩ _ (hmeas (l + 1) J hJ').exp (fun ω => (Real.exp_pos _).le)
          ⟨_, fun ω => Real.exp_le_exp.mpr (hbdd (l + 1) J ω)⟩).trans (ih hJ'.le)
  have := key K 0 (Nat.zero_le _)
  simp_rw [psum_zero] at this
  exact this

end PosteriorSamplingRL.Regret.AuxConc
namespace PosteriorSamplingRL.Regret.AuxConc2

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]
  {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

section premeas

variable (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (l : ℕ) (j : Fin τ)

abbrev pre := preSigma sel R.Mstar R.Msamp R.st R.rw l j

lemma before_le_pre : beforeSigma sel R.Mstar R.Msamp R.st R.rw l ≤ pre R l j :=
  le_sup_of_le_left (le_sup_of_le_left le_sup_left)

lemma pre_Mstar : Measurable[pre R l j] R.Mstar :=
  (comap_measurable R.Mstar).mono
    ((le_sup_of_le_left le_sup_left : _ ≤ beforeSigma sel R.Mstar R.Msamp R.st R.rw l).trans
      (before_le_pre R l j)) le_rfl

lemma pre_Msamp : Measurable[pre R l j] (R.Msamp l) :=
  (comap_measurable (R.Msamp l)).mono (le_sup_of_le_left (le_sup_of_le_left le_sup_right)) le_rfl

lemma pre_hist : Measurable[pre R l j] (R.hist l) :=
  (comap_measurable (R.hist l)).mono
    ((le_sup_right : _ ≤ beforeSigma sel R.Mstar R.Msamp R.st R.rw l).trans
      (before_le_pre R l j)) le_rfl

lemma pre_st_cur (i : Fin (τ + 1)) (hi : i ≤ j.castSucc) : Measurable[pre R l j] (R.st l i) := by
  refine (comap_measurable (R.st l i)).mono ?_ le_rfl
  refine le_sup_of_le_left (le_sup_of_le_right ?_)
  exact le_iSup₂_of_le (f := fun i (_ : i ≤ j.castSucc) =>
    MeasurableSpace.comap (R.st l i) inferInstance) i hi le_rfl

lemma pre_rw_cur (i : Fin τ) (hi : i < j) : Measurable[pre R l j] (R.rw l i) := by
  refine (comap_measurable (R.rw l i)).mono ?_ le_rfl
  refine le_sup_of_le_right ?_
  exact le_iSup₂_of_le (f := fun i (_ : i < j) =>
    MeasurableSpace.comap (R.rw l i) inferInstance) i hi le_rfl

include hsel in
lemma pre_act_cur (i : Fin τ) (hi : i ≤ j) : Measurable[pre R l j] (R.act l i) := by
  have h : Measurable fun p : Policy S A τ × Fin S => p.1 p.2 i :=
    measurable_from_prod_countable_left fun y =>
      (measurable_pi_apply i).comp ((measurable_pi_apply y).comp measurable_id)
  have h2 := h.comp ((hsel.comp (pre_Msamp R l j)).prodMk
    (pre_st_cur R l j i.castSucc (Fin.castSucc_le_castSucc_iff.mpr hi)))
  exact h2

lemma pre_st_prev (l' : ℕ) (hl : l' < l) (i : Fin (τ + 1)) : Measurable[pre R l j] (R.st l' i) := by
  have h : Measurable fun h : Hist S A τ l => (h ⟨l', hl⟩).1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply _))
  have h2 := h.comp (pre_hist R l j)
  exact h2

lemma pre_act_prev (l' : ℕ) (hl : l' < l) (i : Fin τ) : Measurable[pre R l j] (R.act l' i) := by
  have h : Measurable fun h : Hist S A τ l => (h ⟨l', hl⟩).2.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _)))
  have h2 := h.comp (pre_hist R l j)
  exact h2

lemma pre_rw_prev (l' : ℕ) (hl : l' < l) (i : Fin τ) : Measurable[pre R l j] (R.rw l' i) := by
  have h : Measurable fun h : Hist S A τ l => (h ⟨l', hl⟩).2.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _)))
  have h2 := h.comp (pre_hist R l j)
  exact h2

/-- Everything observed strictly before step `j` of episode `l` (states up to the current one,
actions, rewards) is `pre`-measurable. -/
lemma pre_earlier (l' : ℕ) (j' : Fin τ) (h : l' < l ∨ (l' = l ∧ j' < j)) :
    Measurable[pre R l j] (R.st l' j'.castSucc) ∧ Measurable[pre R l j] (R.st l' j'.succ) ∧
      (Measurable sel → Measurable[pre R l j] (R.act l' j')) ∧
      Measurable[pre R l j] (R.rw l' j') := by
  rcases h with h | ⟨rfl, h⟩
  · exact ⟨pre_st_prev R l j l' h _, pre_st_prev R l j l' h _,
      fun _ => pre_act_prev R l j l' h _, pre_rw_prev R l j l' h _⟩
  · refine ⟨pre_st_cur R l' j _ ?_, pre_st_cur R l' j _ ?_,
      fun hs => pre_act_cur R hs l' j _ h.le, pre_rw_cur R l' j _ h⟩
    · rw [Fin.le_def]; simp; omega
    · rw [Fin.le_def, Fin.lt_def] at *; simp; omega

end premeas

end PosteriorSamplingRL.Regret.AuxConc2
namespace PosteriorSamplingRL.Regret.AuxConc3

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib PosteriorSamplingRL.Regret.AuxConc2

/-- Clamp to `[0,1]`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

lemma clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]

/-- The staircase approximation `f_n(y) = (1/n) #{i < n : (i+1)/n ≤ y}`. -/
noncomputable def stair (n : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 / (n : ℝ)) * (Set.Ici (((i : ℝ) + 1) / n)).indicator (fun _ => (1 : ℝ)) y

lemma stair_eq_card (n : ℕ) (y : ℝ) :
    stair n y = (((Finset.range n).filter (fun i : ℕ => ((i : ℝ) + 1) / n ≤ y)).card : ℝ) / n := by
  unfold stair
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : ((i : ℝ) + 1) / n ≤ y <;> simp [Set.indicator, Set.mem_Ici, h]

lemma stair_approx (n : ℕ) (hn : 1 ≤ n) (y : ℝ) : |stair n y - clamp01 y| ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [stair_eq_card]
  rcases lt_or_ge y 0 with hy | hy
  · have : (Finset.range n).filter (fun i : ℕ => ((i : ℝ) + 1) / n ≤ y) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        not_and, not_le]
      intro _; exact lt_of_lt_of_le hy (by positivity)
    rw [this]; simp [clamp01, max_eq_left (min_le_of_left_le hy.le)] <;> positivity
  rcases le_or_gt 1 y with hy1 | hy1
  · have : (Finset.range n).filter (fun i : ℕ => ((i : ℝ) + 1) / n ≤ y) = Finset.range n := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hi
      rw [div_le_iff₀ hn']
      have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      nlinarith
    rw [this, Finset.card_range, div_self hn'.ne', clamp01, min_eq_right hy1, max_eq_right zero_le_one]
    simp <;> positivity
  · -- 0 ≤ y < 1
    set K := ⌊(n : ℝ) * y⌋₊ with hK
    have hny : 0 ≤ (n : ℝ) * y := by positivity
    have hKn : K ≤ n := by
      rw [hK]; apply Nat.floor_le_of_le
      nlinarith
    have hfilt : (Finset.range n).filter (fun i : ℕ => ((i : ℝ) + 1) / n ≤ y) = Finset.range K := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [div_le_iff₀ hn']
      constructor
      · rintro ⟨_, h⟩
        have : i + 1 ≤ K := by
          rw [hK]; apply Nat.le_floor; push_cast; linarith
        omega
      · intro h
        refine ⟨by omega, ?_⟩
        have h1 : ((i + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast h
        have h2 : (K : ℝ) ≤ n * y := Nat.floor_le hny
        push_cast at h1; linarith
    rw [hfilt, Finset.card_range, clamp01_of_mem hy hy1.le]
    have h2 : (K : ℝ) ≤ n * y := Nat.floor_le hny
    have h3 : (n : ℝ) * y < K + 1 := Nat.lt_floor_add_one _
    have e : (K : ℝ) / n - y = ((K : ℝ) - n * y) / n := by field_simp
    rw [e, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    rw [abs_le]; constructor <;> linarith

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]
  {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Visit indicator of `(s, a)` at step `j` of episode `l`. -/
noncomputable def vis (R : PSRLRun F ρ f sel μ) (s : Fin S) (a : Fin A) (l : ℕ) (j : Fin τ)
    (ω : Ω) : ℝ :=
  if R.st l j.castSucc ω = s ∧ R.act l j ω = a then 1 else 0

/-- Transition outcome: the next state lies in `B`. -/
noncomputable def Ztr (R : PSRLRun F ρ f sel μ) (B : Finset (Fin S)) (l : ℕ) (j : Fin τ)
    (ω : Ω) : ℝ :=
  if R.st l j.succ ω ∈ B then 1 else 0

/-- Its conditional mean `P^{M*}_{a}(B | s)`. -/
noncomputable def ptr (R : PSRLRun F ρ f sel μ) (B : Finset (Fin S)) (l : ℕ) (j : Fin τ)
    (ω : Ω) : ℝ :=
  ∑ s' ∈ B, F.P (R.Mstar ω) (R.st l j.castSucc ω) (R.act l j ω) s'

/-- Clamped reward. -/
noncomputable def Zrw (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) (ω : Ω) : ℝ :=
  clamp01 (R.rw l j ω)

/-- Its conditional mean `R̄^{M*}_a(s)`. -/
noncomputable def prw (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) (ω : Ω) : ℝ :=
  meanReward F (R.Mstar ω) (R.st l j.castSucc ω) (R.act l j ω)

lemma vis01 (R : PSRLRun F ρ f sel μ) (s : Fin S) (a : Fin A) (l : ℕ) (j : Fin τ) (ω : Ω) :
    vis R s a l j ω = 0 ∨ vis R s a l j ω = 1 := by
  unfold vis; split_ifs <;> simp

lemma Ztr_mem (R : PSRLRun F ρ f sel μ) (B : Finset (Fin S)) (l : ℕ) (j : Fin τ) (ω : Ω) :
    0 ≤ Ztr R B l j ω ∧ Ztr R B l j ω ≤ 1 := by
  unfold Ztr; split_ifs <;> simp

lemma ptr_mem (R : PSRLRun F ρ f sel μ) (B : Finset (Fin S)) (l : ℕ) (j : Fin τ) (ω : Ω) :
    0 ≤ ptr R B l j ω ∧ ptr R B l j ω ≤ 1 := by
  unfold ptr
  have hk := F.P_kernel (R.Mstar ω) (R.st l j.castSucc ω) (R.act l j ω)
  constructor
  · exact Finset.sum_nonneg fun s' _ => hk.1 s'
  · rw [← hk.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun s' _ _ => hk.1 s'

lemma prw_mem (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) (ω : Ω) :
    0 ≤ prw R l j ω ∧ prw R l j ω ≤ 1 :=
  meanReward_mem F _ _ _

section meas


lemma meas_vis (R : PSRLRun F ρ f sel μ) (s : Fin S) (a : Fin A) (l : ℕ) (j : Fin τ) (l0 : ℕ) (j0 : Fin τ)
    (h1 : Measurable[pre R l0 j0] (R.st l j.castSucc)) (h2 : Measurable[pre R l0 j0] (R.act l j)) :
    Measurable[pre R l0 j0] (vis R s a l j) := by
  have h : Measurable fun p : Fin S × Fin A => if p.1 = s ∧ p.2 = a then (1 : ℝ) else 0 :=
    measurable_of_countable _
  have h3 := h.comp (h1.prodMk h2)
  exact h3

lemma meas_Ztr (R : PSRLRun F ρ f sel μ) (B : Finset (Fin S)) (l : ℕ) (j : Fin τ) (l0 : ℕ) (j0 : Fin τ)
    (h1 : Measurable[pre R l0 j0] (R.st l j.succ)) : Measurable[pre R l0 j0] (Ztr R B l j) := by
  have h : Measurable fun p : Fin S => if p ∈ B then (1 : ℝ) else 0 := measurable_of_countable _
  have h3 := h.comp h1
  exact h3

lemma meas_ptr (R : PSRLRun F ρ f sel μ) (B : Finset (Fin S)) (l : ℕ) (j : Fin τ) (l0 : ℕ) (j0 : Fin τ)
    (h0 : Measurable[pre R l0 j0] R.Mstar) (h1 : Measurable[pre R l0 j0] (R.st l j.castSucc))
    (h2 : Measurable[pre R l0 j0] (R.act l j)) : Measurable[pre R l0 j0] (ptr R B l j) := by
  have h : Measurable fun p : Θ × (Fin S × Fin A) => ∑ s' ∈ B, F.P p.1 p.2.1 p.2.2 s' :=
    measurable_from_prod_countable_left fun sa =>
      Finset.measurable_sum _ fun s' _ => F.P_measurable sa.1 sa.2 s'
  have h3 := h.comp (h0.prodMk (h1.prodMk h2))
  exact h3

lemma meas_prw (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) (l0 : ℕ) (j0 : Fin τ)
    (h0 : Measurable[pre R l0 j0] R.Mstar) (h1 : Measurable[pre R l0 j0] (R.st l j.castSucc))
    (h2 : Measurable[pre R l0 j0] (R.act l j)) : Measurable[pre R l0 j0] (prw R l j) := by
  have h : Measurable fun p : Θ × (Fin S × Fin A) => meanReward F p.1 p.2.1 p.2.2 :=
    measurable_from_prod_countable_left fun sa => measurable_meanReward F sa.1 sa.2
  have h3 := h.comp (h0.prodMk (h1.prodMk h2))
  exact h3

lemma meas_Zrw (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) (l0 : ℕ) (j0 : Fin τ)
    (h1 : Measurable[pre R l0 j0] (R.rw l j)) : Measurable[pre R l0 j0] (Zrw R l j) := by
  unfold Zrw clamp01
  exact measurable_const.max (h1.min measurable_const)

end meas

end PosteriorSamplingRL.Regret.AuxConc3
namespace PosteriorSamplingRL.Regret.AuxConc4

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib PosteriorSamplingRL.Regret.AuxConc2
  PosteriorSamplingRL.Regret.AuxConc3

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]
  {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- `σ(pre_{l,j}, r_{l,j})`: the information before the transition of step `j`. -/
abbrev preT (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) : MeasurableSpace Ω :=
  preSigma sel R.Mstar R.Msamp R.st R.rw l j ⊔ MeasurableSpace.comap (R.rw l j) inferInstance

lemma pre_le_mΩ (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (l : ℕ) (j : Fin τ) :
    pre R l j ≤ mΩ :=
  le_sup_left.trans (AuxTele.pre_le R hsel l j)

lemma ind_abs_le (E : Set Ω) (ω : Ω) : |E.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
  simp only [Set.indicator]; split_ifs <;> simp

lemma tr_transfer [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (B : Finset (Fin S)) (l : ℕ) (j : Fin τ) (Y : Ω → ℝ) (hY : Measurable[preT R l j] Y) (C : ℝ)
    (hYb : ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y ω * Ztr R B l j ω ∂μ = ∫ ω, Y ω * ptr R B l j ω ∂μ := by
  have hle := AuxTele.pre_le R hsel l j
  have hYm : Measurable Y := hY.mono hle le_rfl
  have e1 : ∀ ω, Y ω * Ztr R B l j ω
      = ∑ s' ∈ B, Y ω * {ω | R.st l j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [← Finset.mul_sum]; congr 1
    simp only [Ztr, Set.indicator, Set.mem_setOf_eq]
    rw [Finset.sum_ite_eq]
  have e2 : ∀ ω, Y ω * ptr R B l j ω
      = ∑ s' ∈ B, Y ω * F.P (R.Mstar ω) (R.st l j.castSucc ω) (R.act l j ω) s' := by
    intro ω; rw [ptr, Finset.mul_sum]
  simp_rw [e1, e2]
  have hPm : ∀ s', Measurable fun ω => F.P (R.Mstar ω) (R.st l j.castSucc ω) (R.act l j ω) s' := by
    intro s'
    have h : Measurable fun p : Θ × (Fin S × Fin A) => F.P p.1 p.2.1 p.2.2 s' :=
      measurable_from_prod_countable_left fun sa => F.P_measurable sa.1 sa.2 s'
    have ha : Measurable (R.act l j) :=
      measurable_sel_apply hsel (R.measurable_Msamp l) (R.measurable_st l j.castSucc) j
    have h2 := h.comp (R.measurable_Mstar.prodMk ((R.measurable_st l j.castSucc).prodMk ha))
    exact h2
  have hPb : ∀ s' ω, |F.P (R.Mstar ω) (R.st l j.castSucc ω) (R.act l j ω) s'| ≤ 1 := by
    intro s' ω
    have hk := F.P_kernel (R.Mstar ω) (R.st l j.castSucc ω) (R.act l j ω)
    rw [abs_le]; constructor
    · linarith [hk.1 s']
    · rw [← hk.2]; exact Finset.single_le_sum (fun i _ => hk.1 i) (Finset.mem_univ s')
  rw [integral_finset_sum _ fun s' _ => ?_, integral_finset_sum _ fun s' _ => ?_]
  · apply Finset.sum_congr rfl; intro s' _
    exact AuxTele.transfer hle (R.measurable_st l j.succ (measurableSet_singleton s'))
      (R.transition l j s') hY C hYb
  · apply AuxTele.bdd_integrable (hYm.mul (hPm s')) C
    intro ω; simp only [Pi.mul_apply]; rw [abs_mul]
    calc |Y ω| * |F.P (R.Mstar ω) (R.st l j.castSucc ω) (R.act l j ω) s'| ≤ C * 1 :=
          mul_le_mul (hYb ω) (hPb s' ω) (abs_nonneg _) ((abs_nonneg _).trans (hYb ω))
      _ = C := mul_one _
  · apply AuxTele.bdd_integrable (hYm.mul (measurable_const.indicator
      (R.measurable_st l j.succ (measurableSet_singleton s')))) C
    intro ω; simp only [Pi.mul_apply]; rw [abs_mul]
    calc |Y ω| * |{ω | R.st l j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω| ≤ C * 1 :=
          mul_le_mul (hYb ω) (ind_abs_le _ ω) (abs_nonneg _) ((abs_nonneg _).trans (hYb ω))
      _ = C := mul_one _

/-- `ν_ω = R^{M*}_{a_{l,j}}(s_{l,j})`. -/
noncomputable abbrev νω (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) (ω : Ω) : Measure ℝ :=
  F.ν (R.st l j.castSucc ω) (R.act l j ω) (R.Mstar ω)

lemma νω_prob (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) (ω : Ω) :
    IsProbabilityMeasure (νω R l j ω) := (F.ν_markov _ _).isProbabilityMeasure _

lemma νω_ae (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) (ω : Ω) :
    ∀ᵐ x ∂(νω R l j ω), x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]; exact F.ν_support _ _ _

lemma integral_stair (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    ∫ x, stair n x ∂ν = ∑ i ∈ Finset.range n, (1 / (n : ℝ)) * ν.real (Set.Ici (((i : ℝ) + 1) / n)) := by
  unfold stair
  rw [integral_finset_sum _ fun i _ => ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_const_mul, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
    mul_one]

lemma prw_eq (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) (ω : Ω) :
    prw R l j ω = ∫ x, clamp01 x ∂(νω R l j ω) := by
  unfold prw meanReward
  apply integral_congr_ae
  filter_upwards [νω_ae R l j ω] with x hx
  exact (clamp01_of_mem hx.1 hx.2).symm

lemma rw_transfer [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (l : ℕ) (j : Fin τ) (Y : Ω → ℝ) (hY : Measurable[pre R l j] Y) (C : ℝ)
    (hYb : ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y ω * Zrw R l j ω ∂μ = ∫ ω, Y ω * prw R l j ω ∂μ := by
  have hle := pre_le_mΩ R hsel l j
  have hYm : Measurable Y := hY.mono hle le_rfl
  have hact : Measurable (R.act l j) :=
    measurable_sel_apply hsel (R.measurable_Msamp l) (R.measurable_st l j.castSucc) j
  have hνm : ∀ c : ℝ, Measurable fun ω => (νω R l j ω).real (Set.Ici c) := by
    intro c
    have h : Measurable fun p : Θ × (Fin S × Fin A) => (F.ν p.2.1 p.2.2 p.1).real (Set.Ici c) :=
      measurable_from_prod_countable_left fun sa =>
        ((F.ν sa.1 sa.2).measurable_coe measurableSet_Ici).ennreal_toReal
    have h2 := h.comp (R.measurable_Mstar.prodMk ((R.measurable_st l j.castSucc).prodMk hact))
    exact h2
  have hνb : ∀ c ω, |(νω R l j ω).real (Set.Ici c)| ≤ 1 := by
    intro c ω
    have := νω_prob R l j ω
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hC0 : ∀ ω, 0 ≤ C := fun ω => (abs_nonneg _).trans (hYb ω)
  have hYint : Integrable Y μ := AuxTele.bdd_integrable hYm C hYb
  -- step (a)+(b): staircase identity
  have hstair : ∀ n : ℕ, ∫ ω, Y ω * stair n (R.rw l j ω) ∂μ
      = ∫ ω, Y ω * ∫ x, stair n x ∂(νω R l j ω) ∂μ := by
    intro n
    have e1 : ∀ ω, Y ω * stair n (R.rw l j ω) = ∑ i ∈ Finset.range n, (1 / (n : ℝ)) *
        (Y ω * {ω | R.rw l j ω ∈ Set.Ici (((i : ℝ) + 1) / n)}.indicator (fun _ => (1 : ℝ)) ω) := by
      intro ω; unfold stair; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      simp only [Set.indicator, Set.mem_setOf_eq]; ring
    have e2 : ∀ ω, Y ω * ∫ x, stair n x ∂(νω R l j ω) = ∑ i ∈ Finset.range n, (1 / (n : ℝ)) *
        (Y ω * (νω R l j ω).real (Set.Ici (((i : ℝ) + 1) / n))) := by
      intro ω
      have := νω_prob R l j ω
      rw [integral_stair, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    simp_rw [e1, e2]
    rw [integral_finset_sum _ fun i _ => ?_, integral_finset_sum _ fun i _ => ?_]
    · apply Finset.sum_congr rfl; intro i _
      rw [integral_const_mul, integral_const_mul]
      congr 1
      have hc := R.reward l j (Set.Ici (((i : ℝ) + 1) / n)) measurableSet_Ici
      exact AuxTele.transfer hle ((R.measurable_rw l j) measurableSet_Ici) hc hY C hYb
    · refine (AuxTele.bdd_integrable (hYm.mul (hνm _)) C (fun ω => ?_)).const_mul _
      simp only [Pi.mul_apply]; rw [abs_mul]
      calc |Y ω| * |(νω R l j ω).real (Set.Ici (((i : ℝ) + 1) / n))| ≤ C * 1 :=
            mul_le_mul (hYb ω) (hνb _ ω) (abs_nonneg _) (hC0 ω)
        _ = C := mul_one _
    · refine (AuxTele.bdd_integrable (hYm.mul (measurable_const.indicator
        ((R.measurable_rw l j) measurableSet_Ici))) C (fun ω => ?_)).const_mul _
      simp only [Pi.mul_apply]; rw [abs_mul]
      calc |Y ω| * |{ω | R.rw l j ω ∈ Set.Ici (((i : ℝ) + 1) / n)}.indicator (fun _ => (1 : ℝ)) ω|
          ≤ C * 1 := mul_le_mul (hYb ω) (ind_abs_le _ ω) (abs_nonneg _) (hC0 ω)
        _ = C := mul_one _
  -- measurability of the pieces
  have hstm : ∀ n, Measurable (stair n) := by
    intro n; unfold stair
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      (measurable_const.indicator measurableSet_Ici)
  have hZm : Measurable (Zrw R l j) := by
    unfold Zrw clamp01; exact measurable_const.max ((R.measurable_rw l j).min measurable_const)
  have hpm : Measurable (prw R l j) := by
    have h : Measurable fun p : Θ × (Fin S × Fin A) => meanReward F p.1 p.2.1 p.2.2 :=
      measurable_from_prod_countable_left fun sa => measurable_meanReward F sa.1 sa.2
    have h2 := h.comp (R.measurable_Mstar.prodMk ((R.measurable_st l j.castSucc).prodMk hact))
    exact h2
  have hgm : ∀ n, Measurable fun ω => ∫ x, stair n x ∂(νω R l j ω) := by
    intro n
    have e : (fun ω => ∫ x, stair n x ∂(νω R l j ω)) = fun ω => ∑ i ∈ Finset.range n,
        (1 / (n : ℝ)) * (νω R l j ω).real (Set.Ici (((i : ℝ) + 1) / n)) := by
      funext ω; have := νω_prob R l j ω; exact integral_stair _ n
    rw [e]; exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hνm _)
  -- step (c)-(e): approximation
  have happrox : ∀ n : ℕ, 1 ≤ n →
      |∫ ω, Y ω * Zrw R l j ω ∂μ - ∫ ω, Y ω * prw R l j ω ∂μ| ≤ 2 * C / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiff1 : ∀ ω, |Zrw R l j ω - stair n (R.rw l j ω)| ≤ 1 / n := by
      intro ω; rw [abs_sub_comm]; exact stair_approx n hn _
    have hdiff2 : ∀ ω, |∫ x, stair n x ∂(νω R l j ω) - prw R l j ω| ≤ 1 / n := by
      intro ω
      have := νω_prob R l j ω
      rw [prw_eq, ← integral_sub]
      · calc |∫ x, (stair n x - clamp01 x) ∂(νω R l j ω)|
            ≤ ∫ x, |stair n x - clamp01 x| ∂(νω R l j ω) := abs_integral_le_integral_abs
          _ ≤ ∫ _x, (1 / (n : ℝ)) ∂(νω R l j ω) := by
              apply integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun x => stair_approx n hn x)
          _ = 1 / n := by simp
      · exact Integrable.of_bound (hstm n).aestronglyMeasurable 2 (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · have := stair_approx n hn x; have := clamp01_mem x
            have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hn
            rw [abs_le] at *; linarith
          · unfold stair; exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      · exact Integrable.of_bound (by unfold clamp01; exact measurable_const.max (measurable_id.min measurable_const) :
          Measurable clamp01).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (clamp01_mem x).1]; exact (clamp01_mem x).2)
    have i1 : Integrable (fun ω => Y ω * Zrw R l j ω) μ :=
      AuxTele.bdd_integrable (hYm.mul hZm) C (fun ω => by
        have hz : 0 ≤ Zrw R l j ω ∧ Zrw R l j ω ≤ 1 := clamp01_mem _
        rw [abs_mul, abs_of_nonneg hz.1]
        calc |Y ω| * Zrw R l j ω ≤ C * 1 :=
              mul_le_mul (hYb ω) hz.2 hz.1 (hC0 ω)
          _ = C := mul_one _)
    have i2 : Integrable (fun ω => Y ω * stair n (R.rw l j ω)) μ :=
      AuxTele.bdd_integrable (hYm.mul ((hstm n).comp (R.measurable_rw l j))) (C * 2) (fun ω => by
        rw [abs_mul]
        have h1 := stair_approx n hn (R.rw l j ω)
        have h2 := clamp01_mem (R.rw l j ω)
        have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hn
        have : |stair n (R.rw l j ω)| ≤ 2 := by rw [abs_le] at *; constructor <;> linarith
        exact mul_le_mul (hYb ω) this (abs_nonneg _) (hC0 ω))
    have i3 : Integrable (fun ω => Y ω * ∫ x, stair n x ∂(νω R l j ω)) μ :=
      AuxTele.bdd_integrable (hYm.mul (hgm n)) (C * 2) (fun ω => by
        rw [abs_mul]
        have h1 := hdiff2 ω
        have h2 := prw_mem R l j ω
        have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hn
        have : |∫ x, stair n x ∂(νω R l j ω)| ≤ 2 := by
          rw [abs_le] at *; constructor <;> linarith
        exact mul_le_mul (hYb ω) this (abs_nonneg _) (hC0 ω))
    have i4 : Integrable (fun ω => Y ω * prw R l j ω) μ :=
      AuxTele.bdd_integrable (hYm.mul hpm) C (fun ω => by
        rw [abs_mul, abs_of_nonneg (prw_mem R l j ω).1]
        calc |Y ω| * prw R l j ω ≤ C * 1 :=
              mul_le_mul (hYb ω) (prw_mem R l j ω).2 (prw_mem R l j ω).1 (hC0 ω)
          _ = C := mul_one _)
    have hbound : ∀ (g h : Ω → ℝ), Integrable (fun ω => Y ω * g ω) μ →
        Integrable (fun ω => Y ω * h ω) μ → (∀ ω, |g ω - h ω| ≤ 1 / n) →
        |∫ ω, Y ω * g ω ∂μ - ∫ ω, Y ω * h ω ∂μ| ≤ C / n := by
      intro g h hg hh hgh
      rw [← integral_sub hg hh]
      calc |∫ ω, (Y ω * g ω - Y ω * h ω) ∂μ| ≤ ∫ ω, |Y ω * g ω - Y ω * h ω| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ω, C / n ∂μ := by
            apply integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun ω => ?_)
            show |Y ω * g ω - Y ω * h ω| ≤ C / n
            rw [← mul_sub, abs_mul]
            calc |Y ω| * |g ω - h ω| ≤ C * (1 / n) :=
                  mul_le_mul (hYb ω) (hgh ω) (abs_nonneg _) (hC0 ω)
              _ = C / n := by ring
        _ = C / n := by simp
    have b1 := hbound _ _ i1 i2 hdiff1
    have b2 := hbound _ _ i3 i4 hdiff2
    rw [hstair n] at b1
    calc |∫ ω, Y ω * Zrw R l j ω ∂μ - ∫ ω, Y ω * prw R l j ω ∂μ|
        = |(∫ ω, Y ω * Zrw R l j ω ∂μ - ∫ ω, Y ω * ∫ x, stair n x ∂(νω R l j ω) ∂μ)
          + (∫ ω, Y ω * ∫ x, stair n x ∂(νω R l j ω) ∂μ - ∫ ω, Y ω * prw R l j ω ∂μ)| := by
          ring_nf
      _ ≤ C / n + C / n := (abs_add_le _ _).trans (add_le_add b1 b2)
      _ = 2 * C / n := by ring
  -- conclude
  by_contra hne
  have hpos : 0 < |∫ ω, Y ω * Zrw R l j ω ∂μ - ∫ ω, Y ω * prw R l j ω ∂μ| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  set d := |∫ ω, Y ω * Zrw R l j ω ∂μ - ∫ ω, Y ω * prw R l j ω ∂μ|
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / d)
  have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have h := happrox (n + 1) hn1
  have hn' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hn'] at h
  rw [div_lt_iff₀ hpos] at hn
  push_cast at h
  nlinarith

end PosteriorSamplingRL.Regret.AuxConc4
namespace PosteriorSamplingRL.Regret.AuxConc5

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxConc

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Hypotheses on an adapted `[0,1]`-valued process with predictable mean `p` and predictable
visit indicator `v`, indexed lexicographically by `(l, j)`. -/
structure Proc (K τ : ℕ) (μ : Measure Ω) where
  G : ℕ → Fin τ → MeasurableSpace Ω
  hG : ∀ l j, G l j ≤ mΩ
  Z : ℕ → Fin τ → Ω → ℝ
  p : ℕ → Fin τ → Ω → ℝ
  v : ℕ → Fin τ → Ω → ℝ
  hZm : ∀ l j, Measurable[mΩ] (Z l j)
  hZ : ∀ l j ω, 0 ≤ Z l j ω ∧ Z l j ω ≤ 1
  hp : ∀ l j, Measurable[G l j] (p l j)
  hp01 : ∀ l j ω, 0 ≤ p l j ω ∧ p l j ω ≤ 1
  hv : ∀ l j, Measurable[G l j] (v l j)
  hv01 : ∀ l j ω, v l j ω = 0 ∨ v l j ω = 1
  hprev : ∀ l j l' j', (l' < l ∨ (l' = l ∧ j' < j)) →
    Measurable[G l j] (Z l' j') ∧ Measurable[G l j] (p l' j') ∧ Measurable[G l j] (v l' j')
  htr : ∀ l j (Y : Ω → ℝ), Measurable[G l j] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
    ∫ ω, Y ω * Z l j ω ∂μ = ∫ ω, Y ω * p l j ω ∂μ

namespace Proc

variable {K τ : ℕ}

/-- Number of visits. -/
noncomputable def N (P : Proc K τ μ) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.range K, ∑ j : Fin τ, P.v l j ω

/-- The martingale sum `∑ v (Z - p)`. -/
noncomputable def Ssum (P : Proc K τ μ) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.range K, ∑ j : Fin τ, P.v l j ω * (P.Z l j ω - P.p l j ω)

lemma exp_le_one [IsProbabilityMeasure μ] (P : Proc K τ μ) (t : ℝ) :
    ∫ ω, Real.exp (∑ l ∈ Finset.range K, ∑ j : Fin τ,
      P.v l j ω * (t * (P.Z l j ω - P.p l j ω) - t ^ 2 / 8)) ∂μ ≤ 1 := by
  refine exp_sum_le_one K τ P.G P.hG _ (|t| + t ^ 2 / 8) ?_ ?_ ?_
  · intro l j ω
    rcases P.hv01 l j ω with h | h
    · rw [h, zero_mul, abs_zero]; positivity
    · rw [h, one_mul]
      have hz := P.hZ l j ω; have hq := P.hp01 l j ω
      have h1 : |P.Z l j ω - P.p l j ω| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc |t * (P.Z l j ω - P.p l j ω) - t ^ 2 / 8|
          ≤ |t * (P.Z l j ω - P.p l j ω)| + |t ^ 2 / 8| := abs_sub _ _
        _ ≤ |t| + t ^ 2 / 8 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 8)]
          have := abs_nonneg t
          nlinarith
  · intro l j l' j' h
    obtain ⟨h1, h2, h3⟩ := P.hprev l j l' j' h
    exact h3.mul ((measurable_const.mul (h1.sub h2)).sub measurable_const)
  · intro l j Y hY hY0 hYC
    exact step_bound (P.hG l j) (P.hZm l j) (P.hZ l j) (P.hp l j) (P.hp01 l j) (P.hv l j)
      (P.hv01 l j) (P.htr l j) t hY hY0 hYC

lemma meas_D (P : Proc K τ μ) (t : ℝ) : Measurable fun ω => ∑ l ∈ Finset.range K, ∑ j : Fin τ,
      P.v l j ω * (t * (P.Z l j ω - P.p l j ω) - t ^ 2 / 8) := by
  refine Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun j _ => ?_
  have hv := (P.hv l j).mono (P.hG l j) le_rfl
  have hp := (P.hp l j).mono (P.hG l j) le_rfl
  exact hv.mul ((measurable_const.mul ((P.hZm l j).sub hp)).sub measurable_const)

lemma sum_D (P : Proc K τ μ) (t : ℝ) (ω : Ω) : ∑ l ∈ Finset.range K, ∑ j : Fin τ,
      P.v l j ω * (t * (P.Z l j ω - P.p l j ω) - t ^ 2 / 8) = t * P.Ssum ω - t ^ 2 / 8 * P.N ω := by
  unfold Ssum N
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Exponential tail bound: `P(N = n, S ≥ x) ≤ exp(-2x²/n)`. -/
lemma tail [IsProbabilityMeasure μ] (P : Proc K τ μ) (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) :
    μ.real {ω | P.N ω = n ∧ x ≤ P.Ssum ω} ≤ Real.exp (-(2 * x ^ 2 / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := 4 * x / n
  set f : Ω → ℝ := fun ω => Real.exp (∑ l ∈ Finset.range K, ∑ j : Fin τ,
      P.v l j ω * (t * (P.Z l j ω - P.p l j ω) - t ^ 2 / 8))
  have hfint : Integrable f μ := by
    refine Integrable.of_bound (P.meas_D t).exp.aestronglyMeasurable
      (Real.exp (K * τ * (|t| + t ^ 2 / 8))) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc _ ≤ ∑ l ∈ Finset.range K, ∑ j : Fin τ, (|t| + t ^ 2 / 8) := by
          apply Finset.sum_le_sum; intro l _; apply Finset.sum_le_sum; intro j _
          rcases P.hv01 l j ω with h | h
          · rw [h, zero_mul]; positivity
          · rw [h, one_mul]
            have hz := P.hZ l j ω; have hq := P.hp01 l j ω
            have h1 : |P.Z l j ω - P.p l j ω| ≤ 1 := by rw [abs_le]; constructor <;> linarith
            have h2 := abs_le.mp h1
            have := abs_nonneg t
            have h3 : t * (P.Z l j ω - P.p l j ω) ≤ |t| := by
              calc t * (P.Z l j ω - P.p l j ω) ≤ |t * (P.Z l j ω - P.p l j ω)| := le_abs_self _
                _ = |t| * |P.Z l j ω - P.p l j ω| := abs_mul _ _
                _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left h1 this
                _ = |t| := mul_one _
            nlinarith [sq_nonneg t]
      _ = K * τ * (|t| + t ^ 2 / 8) := by simp [Finset.sum_const]; ring
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le)
    hfint (Real.exp (2 * x ^ 2 / n))
  have hle1 := P.exp_le_one t
  have hsub : {ω | P.N ω = n ∧ x ≤ P.Ssum ω} ⊆ {ω | Real.exp (2 * x ^ 2 / n) ≤ f ω} := by
    intro ω ⟨h1, h2⟩
    simp only [Set.mem_setOf_eq, f]
    rw [sum_D, h1]
    apply Real.exp_le_exp.mpr
    have ht : 0 ≤ t := by positivity
    have : t * x ≤ t * P.Ssum ω := mul_le_mul_of_nonneg_left h2 ht
    have e : 2 * x ^ 2 / n = t * x - t ^ 2 / 8 * n := by
      simp only [t]; field_simp; ring
    rw [e]; linarith
  have h3 := measureReal_mono (μ := μ) hsub
  have hpos := Real.exp_pos (2 * x ^ 2 / n)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hpos]
  nlinarith

/-- The complementary process `1 - Z` with mean `1 - p`. -/
noncomputable def compl [IsFiniteMeasure μ] (P : Proc K τ μ) : Proc K τ μ where
  G := P.G
  hG := P.hG
  Z := fun l j ω => 1 - P.Z l j ω
  p := fun l j ω => 1 - P.p l j ω
  v := P.v
  hZm := fun l j => measurable_const.sub (P.hZm l j)
  hZ := fun l j ω => by have := P.hZ l j ω; constructor <;> linarith
  hp := fun l j => measurable_const.sub (P.hp l j)
  hp01 := fun l j ω => by have := P.hp01 l j ω; constructor <;> linarith
  hv := P.hv
  hv01 := P.hv01
  hprev := fun l j l' j' h => by
    obtain ⟨h1, h2, h3⟩ := P.hprev l j l' j' h
    exact ⟨measurable_const.sub h1, measurable_const.sub h2, h3⟩
  htr := fun l j Y hY hYC => by
    obtain ⟨C, hC⟩ := hYC
    have hYm : Measurable Y := hY.mono (P.hG l j) le_rfl
    have hYi : Integrable Y μ := AuxTele.bdd_integrable hYm C hC
    have hZm := P.hZm l j
    have hpm : Measurable (P.p l j) := (P.hp l j).mono (P.hG l j) le_rfl
    have i1 : Integrable (fun ω => Y ω * P.Z l j ω) μ :=
      AuxTele.bdd_integrable (hYm.mul hZm) C fun ω => by
        rw [abs_mul]; have := P.hZ l j ω
        calc |Y ω| * |P.Z l j ω| ≤ |Y ω| * 1 := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              rw [abs_le]; constructor <;> linarith
          _ ≤ C := by rw [mul_one]; exact hC ω
    have i2 : Integrable (fun ω => Y ω * P.p l j ω) μ :=
      AuxTele.bdd_integrable (hYm.mul hpm) C fun ω => by
        rw [abs_mul]; have := P.hp01 l j ω
        calc |Y ω| * |P.p l j ω| ≤ |Y ω| * 1 := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              rw [abs_le]; constructor <;> linarith
          _ ≤ C := by rw [mul_one]; exact hC ω
    have e1 : (fun ω => Y ω * (1 - P.Z l j ω)) = fun ω => Y ω - Y ω * P.Z l j ω := by
      funext ω; ring
    have e2 : (fun ω => Y ω * (1 - P.p l j ω)) = fun ω => Y ω - Y ω * P.p l j ω := by
      funext ω; ring
    show ∫ ω, Y ω * (1 - P.Z l j ω) ∂μ = ∫ ω, Y ω * (1 - P.p l j ω) ∂μ
    rw [e1, e2, integral_sub hYi i1, integral_sub hYi i2, P.htr l j Y hY ⟨C, hC⟩]

end Proc

end PosteriorSamplingRL.Regret.AuxConc5
namespace PosteriorSamplingRL.Regret.AuxConc6

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib PosteriorSamplingRL.Regret.AuxConc2
  PosteriorSamplingRL.Regret.AuxConc3 PosteriorSamplingRL.Regret.AuxConc4
  PosteriorSamplingRL.Regret.AuxConc5

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]
  {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

lemma cur_meas (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (l : ℕ) (j : Fin τ) :
    Measurable[pre R l j] R.Mstar ∧ Measurable[pre R l j] (R.st l j.castSucc) ∧
      Measurable[pre R l j] (R.act l j) :=
  ⟨pre_Mstar R l j, pre_st_cur R l j j.castSucc le_rfl, pre_act_cur R hsel l j j le_rfl⟩

lemma glob_Ztr (R : PSRLRun F ρ f sel μ) (B : Finset (Fin S)) (l : ℕ) (j : Fin τ) :
    Measurable (Ztr R B l j) := by
  have h : Measurable fun p : Fin S => if p ∈ B then (1 : ℝ) else 0 := measurable_of_countable _
  have h3 := h.comp (R.measurable_st l j.succ)
  exact h3

lemma glob_Zrw (R : PSRLRun F ρ f sel μ) (l : ℕ) (j : Fin τ) : Measurable (Zrw R l j) := by
  unfold Zrw clamp01
  exact measurable_const.max ((R.measurable_rw l j).min measurable_const)

/-- The transition process for `(s, a)` and the subset `B`. -/
noncomputable def trProc [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (K : ℕ) (s : Fin S) (a : Fin A) (B : Finset (Fin S)) : Proc K τ μ where
  G := preT R
  hG := fun l j => sup_le (pre_le_mΩ R hsel l j) (R.measurable_rw l j).comap_le
  Z := Ztr R B
  p := ptr R B
  v := vis R s a
  hZm := glob_Ztr R B
  hZ := Ztr_mem R B
  hp := fun l j => by
    obtain ⟨h0, h1, h2⟩ := cur_meas R hsel l j
    exact (meas_ptr R B l j l j h0 h1 h2).mono le_sup_left le_rfl
  hp01 := ptr_mem R B
  hv := fun l j => by
    obtain ⟨_, h1, h2⟩ := cur_meas R hsel l j
    exact (meas_vis R s a l j l j h1 h2).mono le_sup_left le_rfl
  hv01 := vis01 R s a
  hprev := fun l j l' j' h => by
    obtain ⟨e1, e2, e3, _⟩ := pre_earlier R l j l' j' h
    have h0 := pre_Mstar R l j
    exact ⟨(meas_Ztr R B l' j' l j e2).mono le_sup_left le_rfl,
      (meas_ptr R B l' j' l j h0 e1 (e3 hsel)).mono le_sup_left le_rfl,
      (meas_vis R s a l' j' l j e1 (e3 hsel)).mono le_sup_left le_rfl⟩
  htr := fun l j Y hY hYC => by
    obtain ⟨C, hC⟩ := hYC
    exact tr_transfer R hsel B l j Y hY C hC

/-- The (clamped) reward process for `(s, a)`. -/
noncomputable def rwProc [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (K : ℕ) (s : Fin S) (a : Fin A) : Proc K τ μ where
  G := pre R
  hG := pre_le_mΩ R hsel
  Z := Zrw R
  p := prw R
  v := vis R s a
  hZm := glob_Zrw R
  hZ := fun l j ω => clamp01_mem _
  hp := fun l j => by
    obtain ⟨h0, h1, h2⟩ := cur_meas R hsel l j
    exact meas_prw R l j l j h0 h1 h2
  hp01 := prw_mem R
  hv := fun l j => by
    obtain ⟨_, h1, h2⟩ := cur_meas R hsel l j
    exact meas_vis R s a l j l j h1 h2
  hv01 := vis01 R s a
  hprev := fun l j l' j' h => by
    obtain ⟨e1, _, e3, e4⟩ := pre_earlier R l j l' j' h
    have h0 := pre_Mstar R l j
    exact ⟨meas_Zrw R l' j' l j e4, meas_prw R l' j' l j h0 e1 (e3 hsel),
      meas_vis R s a l' j' l j e1 (e3 hsel)⟩
  htr := fun l j Y hY hYC => by
    obtain ⟨C, hC⟩ := hYC
    exact rw_transfer R hsel l j Y hY C hC

end PosteriorSamplingRL.Regret.AuxConc6
namespace PosteriorSamplingRL.Regret.AuxConc7

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib PosteriorSamplingRL.Regret.AuxConc2
  PosteriorSamplingRL.Regret.AuxConc3 PosteriorSamplingRL.Regret.AuxConc4
  PosteriorSamplingRL.Regret.AuxConc5 PosteriorSamplingRL.Regret.AuxConc6

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]
  {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

section ident

variable (R : PSRLRun F ρ f sel μ) (k : ℕ) (s : Fin S) (a : Fin A) (ω : Ω)

lemma count_vis : (R.count k s a ω : ℝ) = ∑ l ∈ Finset.range k, ∑ j : Fin τ, vis R s a l j ω := by
  unfold PSRLRun.count visitCount
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro j _
  simp only [PSRLRun.visits, Prod.ext_iff, vis]

lemma count_le : (R.count k s a ω : ℝ) ≤ k * τ := by
  unfold PSRLRun.count visitCount
  have h := Finset.card_filter_le (Finset.range k ×ˢ (Finset.univ : Finset (Fin τ)))
    (fun lj => R.visits ω lj.1 lj.2 = (s, a))
  rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

lemma trB_vis (B : Finset (Fin S)) : ∑ s' ∈ B, (R.transCount k s a s' ω : ℝ)
    = ∑ l ∈ Finset.range k, ∑ j : Fin τ, vis R s a l j ω * Ztr R B l j ω := by
  unfold PSRLRun.transCount
  simp_rw [Finset.card_filter]
  push_cast
  simp_rw [Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  simp only [PSRLRun.visits, Prod.ext_iff, vis, Ztr]
  by_cases hc : R.st l j.castSucc ω = s ∧ R.act l j ω = a
  · simp only [hc, and_self, true_and, if_true, one_mul]
    rw [Finset.sum_ite_eq]
  · simp [hc]

lemma ptr_vis (B : Finset (Fin S)) : ∑ l ∈ Finset.range k, ∑ j : Fin τ, vis R s a l j ω * ptr R B l j ω
    = (R.count k s a ω : ℝ) * ∑ s' ∈ B, F.P (R.Mstar ω) s a s' := by
  rw [count_vis, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  unfold vis ptr
  split_ifs with hc
  · rw [hc.1, hc.2]
  · simp

lemma prw_vis : ∑ l ∈ Finset.range k, ∑ j : Fin τ, vis R s a l j ω * prw R l j ω
    = (R.count k s a ω : ℝ) * meanReward F (R.Mstar ω) s a := by
  rw [count_vis, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  unfold vis prw
  split_ifs with hc
  · rw [hc.1, hc.2]
  · simp

lemma rw_vis (hgood : ∀ l < k, ∀ j : Fin τ, R.rw l j ω ∈ Set.Icc (0 : ℝ) 1) :
    R.rewardSum k s a ω = ∑ l ∈ Finset.range k, ∑ j : Fin τ, vis R s a l j ω * Zrw R l j ω := by
  unfold PSRLRun.rewardSum
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl; intro l hl
  apply Finset.sum_congr rfl; intro j _
  have hg := hgood l (Finset.mem_range.mp hl) j
  simp only [PSRLRun.visits, Prod.ext_iff, vis, Zrw, clamp01_of_mem hg.1 hg.2]
  split_ifs <;> simp

lemma trans_total : ∑ s', (R.transCount k s a s' ω : ℝ) = R.count k s a ω := by
  rw [trB_vis, count_vis]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro j _
  simp [Ztr]

end ident

lemma Proc.compl_Ssum [IsProbabilityMeasure μ] {K : ℕ} (P : Proc K τ μ) (ω : Ω) :
    P.compl.Ssum ω = - P.Ssum ω := by
  unfold Proc.Ssum Proc.compl
  simp only
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro l _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma l1_eq (x : Fin S → ℝ) (h : ∑ i, x i = 0) :
    ∑ i, |x i| = 2 * ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ x i), x i := by
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ x i) x
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ x i) (fun i => |x i|)
  have h3 : ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ x i), |x i|
      = ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ x i), x i := by
    apply Finset.sum_congr rfl; intro i hi
    exact abs_of_nonneg (Finset.mem_filter.mp hi).2
  have h4 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ x i), |x i|
      = - ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ x i), x i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i hi
    exact abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2)
  rw [← h2, h3, h4]
  linarith

section path

variable [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ)
  (s : Fin S) (a : Fin A) (ω : Ω)

lemma tr_N (B : Finset (Fin S)) : (trProc R hsel k s a B).N ω = R.count k s a ω := by
  rw [count_vis]; rfl

lemma rw_N : (rwProc R hsel k s a).N ω = R.count k s a ω := by
  rw [count_vis]; rfl

lemma rwc_N : (rwProc R hsel k s a).compl.N ω = R.count k s a ω := by
  rw [count_vis]; rfl

lemma tr_Ssum (B : Finset (Fin S)) : (trProc R hsel k s a B).Ssum ω
    = ∑ s' ∈ B, (R.transCount k s a s' ω : ℝ) - R.count k s a ω * ∑ s' ∈ B, F.P (R.Mstar ω) s a s' := by
  rw [trB_vis, ← ptr_vis, ← Finset.sum_sub_distrib]
  unfold Proc.Ssum
  apply Finset.sum_congr rfl; intro l _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  show vis R s a l j ω * (Ztr R B l j ω - ptr R B l j ω) = _
  ring

lemma rw_Ssum (hgood : ∀ l < k, ∀ j : Fin τ, R.rw l j ω ∈ Set.Icc (0 : ℝ) 1) :
    (rwProc R hsel k s a).Ssum ω
    = R.rewardSum k s a ω - R.count k s a ω * meanReward F (R.Mstar ω) s a := by
  rw [rw_vis R k s a ω hgood, ← prw_vis, ← Finset.sum_sub_distrib]
  unfold Proc.Ssum
  apply Finset.sum_congr rfl; intro l _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  show vis R s a l j ω * (Zrw R l j ω - prw R l j ω) = _
  ring

lemma path (m : ℕ) (hgood : ∀ l < k, ∀ j : Fin τ, R.rw l j ω ∈ Set.Icc (0 : ℝ) 1)
    (hn : 1 ≤ R.count k s a ω)
    (hfail : ¬ (∑ s', |R.Phat k s a s' ω - F.P (R.Mstar ω) s a s'| ≤ R.β m k s a ω ∧
      |R.Rhat k s a ω - meanReward F (R.Mstar ω) s a| ≤ R.β m k s a ω)) :
    (∃ B, (R.count k s a ω : ℝ) * R.β m k s a ω / 2 ≤ (trProc R hsel k s a B).Ssum ω) ∨
      (R.count k s a ω : ℝ) * R.β m k s a ω / 2 ≤ (rwProc R hsel k s a).Ssum ω ∨
      (R.count k s a ω : ℝ) * R.β m k s a ω / 2 ≤ (rwProc R hsel k s a).compl.Ssum ω := by
  set n : ℝ := ((R.count k s a ω : ℕ) : ℝ) with hn_def
  have hn' : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hβ : 0 ≤ R.β m k s a ω := Real.sqrt_nonneg _
  rw [not_and_or, not_le, not_le] at hfail
  rcases hfail with h | h
  · left
    set x : Fin S → ℝ := fun s' => R.Phat k s a s' ω - F.P (R.Mstar ω) s a s'
    have hsum : ∑ s', x s' = 0 := by
      simp only [x, Finset.sum_sub_distrib, PSRLRun.Phat]
      rw [← Finset.sum_div, trans_total, ← hn_def, div_self hn0.ne', (F.P_kernel _ _ _).2]
      ring
    rw [l1_eq x hsum] at h
    refine ⟨Finset.univ.filter (fun i => 0 ≤ x i), ?_⟩
    rw [tr_Ssum, ← hn_def]
    have e : ∑ s' ∈ Finset.univ.filter (fun i => 0 ≤ x i), x s'
        = (∑ s' ∈ Finset.univ.filter (fun i => 0 ≤ x i), (R.transCount k s a s' ω : ℝ)) / n
          - ∑ s' ∈ Finset.univ.filter (fun i => 0 ≤ x i), F.P (R.Mstar ω) s a s' := by
      simp only [x, Finset.sum_sub_distrib, PSRLRun.Phat, Finset.sum_div]
      rw [hn_def]
    rw [e] at h
    have h2 : R.β m k s a ω / 2 < (∑ s' ∈ Finset.univ.filter (fun i => 0 ≤ x i),
        (R.transCount k s a s' ω : ℝ)) / n
          - ∑ s' ∈ Finset.univ.filter (fun i => 0 ≤ x i), F.P (R.Mstar ω) s a s' := by linarith
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hn0] at h2
    nlinarith
  · right
    have e : n * (R.Rhat k s a ω - meanReward F (R.Mstar ω) s a)
        = R.rewardSum k s a ω - n * meanReward F (R.Mstar ω) s a := by
      unfold PSRLRun.Rhat; rw [← hn_def]; field_simp
    rcases lt_abs.mp h with h1 | h1
    · left
      rw [rw_Ssum R hsel k s a ω hgood, ← hn_def, ← e]
      nlinarith
    · right
      rw [Proc.compl_Ssum, rw_Ssum R hsel k s a ω hgood, ← hn_def, ← e]
      nlinarith

end path

lemma conf_zero (R : PSRLRun F ρ f sel μ) (m k : ℕ) (s : Fin S) (a : Fin A) (ω : Ω)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hm : 1 ≤ m) (h0 : R.count k s a ω = 0) :
    ∑ s', |R.Phat k s a s' ω - F.P (R.Mstar ω) s a s'| ≤ R.β m k s a ω ∧
      |R.Rhat k s a ω - meanReward F (R.Mstar ω) s a| ≤ R.β m k s a ω := by
  have hβ : 1 ≤ R.β m k s a ω := by
    unfold PSRLRun.β
    rw [h0]
    simp only [Nat.cast_zero, max_eq_left (zero_le_one' ℝ), div_one]
    refine le_trans (le_of_eq Real.sqrt_one.symm) (Real.sqrt_le_sqrt ?_)
    have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hk : (1 : ℝ) ≤ (k : ℝ) * τ + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) * τ := by positivity
      linarith
    have hQ : 2 ≤ 2 * (S : ℝ) * A * m * ((k : ℝ) * τ + 1) := by
      have h1 : 1 ≤ (S : ℝ) * A := one_le_mul_of_one_le_of_one_le hS' hA'
      have h2 : 1 ≤ (S : ℝ) * A * m := one_le_mul_of_one_le_of_one_le h1 hm'
      have h3 : 1 ≤ (S : ℝ) * A * m * ((k : ℝ) * τ + 1) := one_le_mul_of_one_le_of_one_le h2 hk
      linarith
    have hL : Real.log 2 ≤ Real.log (2 * (S : ℝ) * A * m * ((k : ℝ) * τ + 1)) :=
      Real.log_le_log (by norm_num) hQ
    have := Real.log_two_gt_d9
    nlinarith
  unfold PSRLRun.Phat PSRLRun.Rhat
  rw [h0]
  simp only [Nat.cast_zero, div_zero, zero_sub, abs_neg]
  have hk := F.P_kernel (R.Mstar ω) s a
  have hr := meanReward_mem F (R.Mstar ω) s a
  constructor
  · rw [Finset.sum_congr rfl fun s' _ => abs_of_nonneg (hk.1 s'), hk.2]; exact hβ
  · rw [abs_of_nonneg hr.1]; linarith [hr.2]

lemma null_rw [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (l : ℕ) (j : Fin τ) : μ.real {ω | R.rw l j ω ∉ Set.Icc (0 : ℝ) 1} = 0 := by
  have hE : MeasurableSet {ω | R.rw l j ω ∈ (Set.Icc (0 : ℝ) 1)ᶜ} :=
    (R.measurable_rw l j) measurableSet_Icc.compl
  have hc := R.reward l j (Set.Icc (0 : ℝ) 1)ᶜ measurableSet_Icc.compl
  have h := AuxTele.transfer (pre_le_mΩ R hsel l j) hE hc (Z := fun _ => (1 : ℝ))
    measurable_const 1 (fun _ => by simp)
  simp only [one_mul, F.ν_support, ENNReal.toReal_zero, integral_zero] at h
  rw [integral_indicator_const _ hE, smul_eq_mul, mul_one] at h
  exact h

end PosteriorSamplingRL.Regret.AuxConc7
namespace PosteriorSamplingRL.Regret.AuxConc8

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib PosteriorSamplingRL.Regret.AuxConc2
  PosteriorSamplingRL.Regret.AuxConc3 PosteriorSamplingRL.Regret.AuxConc4
  PosteriorSamplingRL.Regret.AuxConc5 PosteriorSamplingRL.Regret.AuxConc6
  PosteriorSamplingRL.Regret.AuxConc7

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]
  {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The radius `b_n = √(14 S L / max 1 n)`. -/
noncomputable def bn (S : ℕ) (L : ℝ) (n : ℕ) : ℝ := Real.sqrt (14 * (S : ℝ) * L / max 1 (n : ℝ))

lemma ev_exp (S : ℕ) (L : ℝ) (hL : 0 ≤ L) (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-(2 * ((n : ℝ) * bn S L n / 2) ^ 2 / n)) = Real.exp (-(7 * S * L)) := by
  congr 1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hb : bn S L n ^ 2 = 14 * S * L / n := by
    unfold bn; rw [max_eq_right hn', Real.sq_sqrt (by positivity)]
  have e : 2 * ((n : ℝ) * bn S L n / 2) ^ 2 / n = n * bn S L n ^ 2 / 2 := by
    field_simp
  rw [e, hb]; field_simp; ring

lemma arith (S A m k τ : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hm : 1 ≤ m) :
    (S : ℝ) * A * ((k * τ : ℕ) : ℝ) * ((2 : ℝ) ^ S + 2) *
      Real.exp (-(7 * S * Real.log (2 * (S : ℝ) * A * m * ((k : ℝ) * τ + 1)))) ≤ 1 / (m : ℝ) := by
  set Q : ℝ := 2 * (S : ℝ) * A * m * ((k : ℝ) * τ + 1) with hQ
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkτ : (0 : ℝ) ≤ (k : ℝ) * τ := by positivity
  have h1 : 1 ≤ (S : ℝ) * A := one_le_mul_of_one_le_of_one_le hS' hA'
  have h2 : 1 ≤ (S : ℝ) * A * m := one_le_mul_of_one_le_of_one_le h1 hm'
  have hQ2 : 2 ≤ Q := by
    have h3 : 1 ≤ (S : ℝ) * A * m * ((k : ℝ) * τ + 1) :=
      one_le_mul_of_one_le_of_one_le h2 (by linarith)
    rw [hQ]; linarith
  have hQ0 : 0 < Q := by linarith
  have hexp : Real.exp (-(7 * S * Real.log Q)) = 1 / Q ^ (7 * S) := by
    rw [Real.exp_neg, ← one_div]
    congr 1
    rw [show 7 * (S : ℝ) * Real.log Q = ((7 * S : ℕ) : ℝ) * Real.log Q by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hQ0]
  rw [hexp]
  have hX : (S : ℝ) * A * ((k * τ : ℕ) : ℝ) * m ≤ Q := by
    push_cast
    have : (S : ℝ) * A * (k * τ) * m = (S * A * m) * (k * τ) := by ring
    rw [this, hQ]
    nlinarith
  have h2S : (2 : ℝ) ^ S + 2 ≤ Q ^ (S + 1) := by
    have h22 : (2 : ℝ) ≤ 2 ^ S := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) hS
    calc (2 : ℝ) ^ S + 2 ≤ 2 ^ (S + 1) := by rw [pow_succ]; linarith
      _ ≤ Q ^ (S + 1) := pow_le_pow_left₀ (by norm_num) hQ2 _
  have hpow : Q ^ (S + 2) ≤ Q ^ (7 * S) := pow_le_pow_right₀ (by linarith) (by omega)
  have hX0 : (0 : ℝ) ≤ (S : ℝ) * A * ((k * τ : ℕ) : ℝ) * m := by positivity
  have hmain : (S : ℝ) * A * ((k * τ : ℕ) : ℝ) * ((2 : ℝ) ^ S + 2) * m ≤ Q ^ (7 * S) := by
    calc (S : ℝ) * A * ((k * τ : ℕ) : ℝ) * ((2 : ℝ) ^ S + 2) * m
        = ((S : ℝ) * A * ((k * τ : ℕ) : ℝ) * m) * ((2 : ℝ) ^ S + 2) := by ring
      _ ≤ Q * Q ^ (S + 1) := mul_le_mul hX h2S (by positivity) hQ0.le
      _ = Q ^ (S + 2) := by ring
      _ ≤ Q ^ (7 * S) := hpow
  have hm0 : (0 : ℝ) < m := by linarith
  have hQp : 0 < Q ^ (7 * S) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hQp hm0, one_mul]
  exact hmain

section events

variable [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) (L : ℝ)

def Etr (s : Fin S) (a : Fin A) (n : ℕ) (B : Finset (Fin S)) : Set Ω :=
  {ω | (trProc R hsel k s a B).N ω = n ∧ (n : ℝ) * bn S L n / 2 ≤ (trProc R hsel k s a B).Ssum ω}

def Erw (s : Fin S) (a : Fin A) (n : ℕ) : Set Ω :=
  {ω | (rwProc R hsel k s a).N ω = n ∧ (n : ℝ) * bn S L n / 2 ≤ (rwProc R hsel k s a).Ssum ω}

def Erwc (s : Fin S) (a : Fin A) (n : ℕ) : Set Ω :=
  {ω | (rwProc R hsel k s a).compl.N ω = n ∧
    (n : ℝ) * bn S L n / 2 ≤ (rwProc R hsel k s a).compl.Ssum ω}

def Ev (s : Fin S) (a : Fin A) (n : ℕ) : Set Ω :=
  (⋃ B ∈ (Finset.univ : Finset (Finset (Fin S))), Etr R hsel k L s a n B) ∪ Erw R hsel k L s a n
    ∪ Erwc R hsel k L s a n

lemma Ev_le (hL : 0 ≤ L) (s : Fin S) (a : Fin A) (n : ℕ) (hn : 1 ≤ n) :
    μ.real (Ev R hsel k L s a n) ≤ ((2 : ℝ) ^ S + 2) * Real.exp (-(7 * S * L)) := by
  have hx : 0 ≤ (n : ℝ) * bn S L n / 2 := by unfold bn; positivity
  have h1 : ∀ B, μ.real (Etr R hsel k L s a n B) ≤ Real.exp (-(7 * S * L)) := by
    intro B
    rw [← ev_exp S L hL n hn]
    exact Proc.tail _ n (by omega) _ hx
  have h2 : μ.real (Erw R hsel k L s a n) ≤ Real.exp (-(7 * S * L)) := by
    rw [← ev_exp S L hL n hn]
    exact Proc.tail _ n (by omega) _ hx
  have h3 : μ.real (Erwc R hsel k L s a n) ≤ Real.exp (-(7 * S * L)) := by
    rw [← ev_exp S L hL n hn]
    exact Proc.tail _ n (by omega) _ hx
  have hB : μ.real (⋃ B ∈ (Finset.univ : Finset (Finset (Fin S))), Etr R hsel k L s a n B)
      ≤ (2 : ℝ) ^ S * Real.exp (-(7 * S * L)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun B _ => h1 B).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    push_cast; ring
  unfold Ev
  calc _ ≤ μ.real ((⋃ B ∈ (Finset.univ : Finset (Finset (Fin S))), Etr R hsel k L s a n B) ∪
        Erw R hsel k L s a n) + μ.real (Erwc R hsel k L s a n) := measureReal_union_le _ _
    _ ≤ μ.real (⋃ B ∈ (Finset.univ : Finset (Finset (Fin S))), Etr R hsel k L s a n B) +
        μ.real (Erw R hsel k L s a n) + μ.real (Erwc R hsel k L s a n) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ _ := by linarith

end events

lemma main [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (m k : ℕ) (hk : k < m) :
    μ.real {ω | ¬ R.InConf m k (R.Mstar ω) ω} ≤ 1 / (m : ℝ) := by
  have hm : 1 ≤ m := by omega
  set L : ℝ := Real.log (2 * (S : ℝ) * A * m * ((k : ℝ) * τ + 1)) with hL_def
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h1 : 1 ≤ (S : ℝ) * A := one_le_mul_of_one_le_of_one_le hS' hA'
    have h2 : 1 ≤ (S : ℝ) * A * m := one_le_mul_of_one_le_of_one_le h1 hm'
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * τ := by positivity
    have h3 : 1 ≤ (S : ℝ) * A * m * ((k : ℝ) * τ + 1) :=
      one_le_mul_of_one_le_of_one_le h2 (by linarith)
    linarith
  have hβb : ∀ s a ω, R.β m k s a ω = bn S L (R.count k s a ω) := fun _ _ _ => rfl
  set Null : Set Ω := ⋃ l ∈ Finset.range k, ⋃ j ∈ (Finset.univ : Finset (Fin τ)),
    {ω | R.rw l j ω ∉ Set.Icc (0 : ℝ) 1} with hNull_def
  set U : Set Ω := ⋃ s ∈ (Finset.univ : Finset (Fin S)), ⋃ a ∈ (Finset.univ : Finset (Fin A)),
    ⋃ n ∈ Finset.Icc 1 (k * τ), Ev R hsel k L s a n with hU_def
  have hsub : {ω | ¬ R.InConf m k (R.Mstar ω) ω} ⊆ Null ∪ U := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    by_cases hg : ∀ l < k, ∀ j : Fin τ, R.rw l j ω ∈ Set.Icc (0 : ℝ) 1
    · right
      unfold PSRLRun.InConf at hω
      obtain ⟨s, hs⟩ := not_forall.mp hω
      obtain ⟨a, ha⟩ := not_forall.mp hs
      rcases Nat.eq_zero_or_pos (R.count k s a ω) with h0 | hpos
      · exact absurd (conf_zero R m k s a ω hS hA hm h0) ha
      · have hle : R.count k s a ω ≤ k * τ := by
          have := count_le R k s a ω
          exact_mod_cast this
        have hp := path R hsel k s a ω m hg hpos ha
        rw [hβb] at hp
        simp only [hU_def, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and,
          Finset.mem_Icc]
        refine ⟨s, a, R.count k s a ω, ⟨hpos, hle⟩, ?_⟩
        unfold Ev
        rcases hp with ⟨B, hB⟩ | hB | hB
        · left; left
          simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and]
          exact ⟨B, tr_N R hsel k s a ω B, hB⟩
        · left; right; exact ⟨rw_N R hsel k s a ω, hB⟩
        · right; exact ⟨rwc_N R hsel k s a ω, hB⟩
    · left
      push_neg at hg
      obtain ⟨l, hl, j, hj⟩ := hg
      simp only [hNull_def, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and,
        Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨l, hl, j, hj⟩
  have hNull : μ.real Null ≤ 0 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine Finset.sum_nonpos fun l _ => (measureReal_biUnion_finset_le _ _).trans ?_
    refine Finset.sum_nonpos fun j _ => le_of_eq (null_rw R hsel l j)
  have hU : μ.real U ≤ (S : ℝ) * A * ((k * τ : ℕ) : ℝ) * ((2 : ℝ) ^ S + 2) *
      Real.exp (-(7 * S * L)) := by
    calc μ.real U ≤ ∑ s : Fin S, ∑ a : Fin A, ∑ n ∈ Finset.Icc 1 (k * τ),
          μ.real (Ev R hsel k L s a n) := by
          refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          exact measureReal_biUnion_finset_le _ _
      _ ≤ ∑ s : Fin S, ∑ a : Fin A, ∑ n ∈ Finset.Icc 1 (k * τ),
          ((2 : ℝ) ^ S + 2) * Real.exp (-(7 * S * L)) := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun n hn => ?_
          exact Ev_le R hsel k L hL s a n (Finset.mem_Icc.mp hn).1
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
            nsmul_eq_mul, add_tsub_cancel_right]
          ring
  calc μ.real {ω | ¬ R.InConf m k (R.Mstar ω) ω} ≤ μ.real (Null ∪ U) := measureReal_mono hsub
    _ ≤ μ.real Null + μ.real U := measureReal_union_le _ _
    _ ≤ 0 + (S : ℝ) * A * ((k * τ : ℕ) : ℝ) * ((2 : ℝ) ^ S + 2) * Real.exp (-(7 * S * L)) :=
        add_le_add hNull hU
    _ ≤ 1 / (m : ℝ) := by rw [zero_add]; exact arith S A m k τ hS hA hm

end PosteriorSamplingRL.Regret.AuxConc8

open PosteriorSamplingRL.Regret

theorem solution (S A τ : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hτ : 1 ≤ τ)
    (Θ : Type) [MeasurableSpace Θ] (F : MDPFamily S A Θ) (ρ : Fin S → ℝ) (hρ : IsDist ρ)
    (f : Measure Θ) (sel : Θ → Policy S A τ) (hsel : ∀ θ, IsOptimal F θ (sel θ))
    (hsel_meas : Measurable sel)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : PSRLRun F ρ f sel μ) (m k : ℕ) (hk : k < m) :
    μ.real {ω | ¬ R.InConf m k (R.Mstar ω) ω} ≤ 1 / (m : ℝ) :=
  PosteriorSamplingRL.Regret.AuxConc8.main R hsel_meas hS hA m k hk

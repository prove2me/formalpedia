-- Prove2me | solution 1 for SelDisclosure.theorem_14
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:44:41.614631+00:00
-- url     : https://prove2.me/submissions/0be3b523-ce3c-4e6e-8cfa-3c501a99d9a8

import Mathlib
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_d6.hex_21.Def_SelDisclosure_GeneralData
import Definitions.hex_16.hex_ee.Def_SelDisclosure_poolValue
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame


open MeasureTheory ProbabilityTheory Filter

namespace SelDisclosure.CE

/-! ### The data-mass density `g(x) = max(0, 6x(1-x))` -/

noncomputable def gfun (x : ℝ) : ℝ := max 0 (6 * x * (1 - x))

lemma gfun_nonneg (x : ℝ) : 0 ≤ gfun x := le_max_left _ _

lemma gfun_support (x : ℝ) (hx : x ∉ Set.Icc (0:ℝ) 1) : gfun x = 0 := by
  unfold gfun; apply max_eq_left
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h <;> nlinarith

lemma gfun_of_mem (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : gfun x = 6 * x * (1 - x) := by
  unfold gfun; apply max_eq_right; obtain ⟨h0, h1⟩ := hx; nlinarith

lemma gfun_eq_indicator : gfun = Set.indicator (Set.Icc 0 1) (fun x => 6 * x * (1 - x)) := by
  funext x
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem hx, gfun_of_mem x hx]
  · rw [Set.indicator_of_notMem hx, gfun_support x hx]

lemma gfun_cont : Continuous gfun := continuous_const.max (by fun_prop)

lemma gfun_integrable : Integrable gfun := by
  rw [gfun_eq_indicator]
  exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

lemma gfun_total : ∫ x, gfun x = 1 := by
  rw [gfun_eq_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have : (fun x : ℝ => 6 * x * (1 - x)) = fun x => 6 * x - 6 * x ^ 2 := by funext x; ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · simp [integral_pow]; norm_num
  · exact (by fun_prop : Continuous fun x : ℝ => 6 * x).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ => 6 * x ^ 2).intervalIntegrable _ _

/-- The polynomial `p(x) = 6x(1-x)`. -/
noncomputable def pfun (x : ℝ) : ℝ := 6 * x * (1 - x)

lemma pfun_contDiff : ContDiff ℝ ⊤ pfun := by unfold pfun; fun_prop

lemma leftDerivIter_gfun (n : ℕ) :
    ∀ y ∈ Set.Ioc (0:ℝ) 1, leftDerivIter gfun n y = iteratedDeriv n pfun y := by
  induction n with
  | zero =>
    intro y hy
    simp only [leftDerivIter, iteratedDeriv_zero]
    exact gfun_of_mem y (Set.Ioc_subset_Icc_self hy)
  | succ n ih =>
    intro y hy
    simp only [leftDerivIter]
    have hev : leftDerivIter gfun n =ᶠ[nhdsWithin y (Set.Iic y)] iteratedDeriv n pfun := by
      have : Set.Ioc 0 y ∈ nhdsWithin y (Set.Iic y) := Ioc_mem_nhdsLE hy.1
      filter_upwards [this] with z hz
      exact ih z ⟨hz.1, hz.2.trans hy.2⟩
    rw [hev.derivWithin_eq (ih y hy)]
    have hd : DifferentiableAt ℝ (iteratedDeriv n pfun) y :=
      (pfun_contDiff.differentiable_iteratedDeriv n (by simp)) y
    rw [hd.derivWithin (uniqueDiffWithinAt_Iic y), iteratedDeriv_succ]

lemma gfun_mainText : ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (leftDerivIter gfun n) (Set.Iic x) x := by
  intro n x hx
  have hev : leftDerivIter gfun n =ᶠ[nhdsWithin x (Set.Iic x)] iteratedDeriv n pfun := by
    have : Set.Ioc 0 x ∈ nhdsWithin x (Set.Iic x) := Ioc_mem_nhdsLE hx.1
    filter_upwards [this] with z hz
    exact leftDerivIter_gfun n z ⟨hz.1, hz.2.trans hx.2⟩
  have hd : DifferentiableAt ℝ (iteratedDeriv n pfun) x :=
    (pfun_contDiff.differentiable_iteratedDeriv n (by simp)) x
  exact hd.differentiableWithinAt.congr_of_eventuallyEq hev (leftDerivIter_gfun n x hx)

end SelDisclosure.CE



open MeasureTheory ProbabilityTheory Filter

namespace SelDisclosure.CE

/-- The counterexample game: two states `θ = (0, 1)`, prior `(1, 0)`, two outcomes,
`f_j = δ_j`, data-mass density `gfun` in both states. -/
noncomputable def G0 : Game 2 (Fin 2) where
  θ := ![0, 1]
  θ_mono := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  prior := ![1, 0]
  prior_nonneg := by intro j; fin_cases j <;> simp
  prior_sum := by simp
  f := fun j d => if d = j then 1 else 0
  f_nonneg := by intro j d; split_ifs <;> norm_num
  f_sum := by intro j; simp
  g := fun _ => gfun
  g_nonneg := fun _ x => gfun_nonneg x
  g_support := fun _ x hx => gfun_support x hx
  g_integrable := fun _ => gfun_integrable
  g_total := fun _ => gfun_total

lemma G0_mainText : MainTextData G0 :=
  ⟨gfun, fun _ => rfl, gfun_cont.continuousOn, by simp [gfun], gfun_mainText⟩

lemma G0_general : GeneralData G0 := fun _ => gfun_cont

lemma dataset_G0_apply (t : ℝ × Fin 2) (d : Fin 2) :
    dataset G0 t d = if d = t.2 then t.1 else 0 := by
  simp [dataset, G0]

lemma measurable_dataset_G0 : Measurable (dataset G0) := by
  apply measurable_pi_lambda
  intro d
  have : (fun t : ℝ × Fin 2 => dataset G0 t d) =
      fun t => t.1 * (fun k : Fin 2 => if d = k then (1:ℝ) else 0) t.2 := by
    funext t; simp [dataset, G0]
  rw [this]
  exact measurable_fst.mul
    ((measurable_of_countable (fun k : Fin 2 => if d = k then (1:ℝ) else 0)).comp measurable_snd)

/-- Truthful strategy: every type reports its full dataset. -/
noncomputable def σ0 : Kernel (ℝ × Fin 2) (Fin 2 → ℝ) :=
  Kernel.deterministic (dataset G0) measurable_dataset_G0

/-- The data-mass law. -/
noncomputable def ν : Measure ℝ := volume.withDensity (fun μ => ENNReal.ofReal (gfun μ))

instance : SFinite ν := by unfold ν; infer_instance

lemma typeLaw_G0 : typeLaw G0 = ν.map (fun μ : ℝ => (μ, (0 : Fin 2))) := by
  simp [typeLaw, G0, Fin.sum_univ_two, ν]

lemma postMean_G0 (β : (Fin 2 → ℝ) → Fin 2 → ℝ) (m : Fin 2 → ℝ) :
    postMean G0 β m = β m 1 := by
  simp [postMean, G0, Fin.sum_univ_two]

/-- Belief: all weight on state `0`. -/
def e0 : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
/-- Belief: all weight on state `1`. -/
def e1 : Fin 2 → ℝ := fun j => if j = 1 then 1 else 0

lemma e0_belief : IsBeliefVec e0 := ⟨by intro j; unfold e0; split_ifs <;> norm_num, by simp [e0]⟩
lemma e1_belief : IsBeliefVec e1 := ⟨by intro j; unfold e1; split_ifs <;> norm_num, by simp [e1]⟩

/-- Pessimistic beliefs. -/
def βQ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ => e0

open Classical in
/-- Beliefs that read a nonzero state-1 dataset as state 1. -/
noncomputable def βP : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  fun m => if m 0 = 0 ∧ 0 < m 1 then e1 else e0

lemma measurable_βP (j : Fin 2) : Measurable fun m => βP m j := by
  classical
  have hs : MeasurableSet {m : Fin 2 → ℝ | m 0 = 0 ∧ 0 < m 1} :=
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  have : (fun m => βP m j) = Set.piecewise {m : Fin 2 → ℝ | m 0 = 0 ∧ 0 < m 1}
      (fun _ => e1 j) (fun _ => e0 j) := by
    funext m; simp only [βP, Set.piecewise, Set.mem_ofPred_eq]; split_ifs <;> rfl
  rw [this]
  exact Measurable.piecewise hs measurable_const measurable_const

lemma measurable_ds0 : Measurable (fun μ : ℝ => dataset G0 (μ, 0)) :=
  measurable_dataset_G0.comp (measurable_id.prodMk measurable_const)

lemma measurable_pair0 : Measurable (fun μ : ℝ => (μ, (0 : Fin 2))) :=
  measurable_id.prodMk measurable_const

lemma measurable_full0 : Measurable (fun μ : ℝ => ((μ, (0 : Fin 2)), dataset G0 (μ, 0))) :=
  measurable_pair0.prodMk measurable_ds0

lemma measurable_graph : Measurable (fun t : ℝ × Fin 2 => (t, dataset G0 t)) :=
  measurable_id.prodMk measurable_dataset_G0

lemma jointLaw_G0 : jointLaw G0 σ0 = ν.map (fun μ : ℝ => ((μ, (0 : Fin 2)), dataset G0 (μ, 0))) := by
  simp only [jointLaw, σ0]
  rw [typeLaw_G0, Measure.compProd_deterministic, Measure.map_map measurable_graph measurable_pair0]
  rfl

lemma msgLaw_G0 : msgLaw G0 σ0 = ν.map (fun μ : ℝ => dataset G0 (μ, 0)) := by
  rw [msgLaw, jointLaw_G0, Measure.map_map measurable_snd measurable_full0]
  rfl

/-- Bayes consistency of the truthful strategy, for beliefs equal to `e0` on state-0 datasets. -/
lemma bayes_of (β : (Fin 2 → ℝ) → Fin 2 → ℝ) (hβm : ∀ j, Measurable fun m => β m j)
    (h0 : ∀ μ : ℝ, β (dataset G0 (μ, 0)) = e0) : BayesConsistent G0 σ0 β := by
  refine ⟨hβm, ?_⟩
  intro j A hA
  have hmeasA : MeasurableSet {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = j ∧ p.2 ∈ A} :=
    ((measurableSet_singleton j).preimage (measurable_snd.comp measurable_fst)).inter
      (hA.preimage measurable_snd)
  rw [jointLaw_G0, msgLaw_G0, Measure.map_apply measurable_full0 hmeasA,
    setLIntegral_map hA ((hβm j).ennreal_ofReal) measurable_ds0]
  simp_rw [h0]
  rw [setLIntegral_const]
  fin_cases j
  · simp [e0]
    rfl
  · simp [e0]

end SelDisclosure.CE



open MeasureTheory ProbabilityTheory Filter

namespace SelDisclosure.CE

lemma σ0_apply (t : ℝ × Fin 2) : σ0 t = Measure.dirac (dataset G0 t) := by
  simp [σ0, Kernel.deterministic_apply]

lemma canSend_self (t : ℝ × Fin 2) (ht : t.1 ∈ Set.Icc (0:ℝ) 1) :
    CanSend (dataset G0 t) (dataset G0 t) := by
  refine ⟨?_, le_refl _⟩
  intro d
  rw [dataset_G0_apply]
  split_ifs
  · exact ht.1
  · exact le_refl _

lemma outcome_eq (β : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) (hx : CanSend x x)
    (hopt : ∀ m', CanSend x m' → postMean G0 β m' ≤ postMean G0 β x) :
    outcomeAt G0 β x = postMean G0 β x := by
  unfold outcomeAt
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  exact hopt m hm

lemma imitEq_of (β : (Fin 2 → ℝ) → Fin 2 → ℝ) (hbel : ∀ m, IsBeliefVec (β m))
    (hβm : ∀ j, Measurable fun m => β m j) (h0 : ∀ μ : ℝ, β (dataset G0 (μ, 0)) = e0)
    (hopt : ∀ t : ℝ × Fin 2, t.1 ∈ Set.Icc (0:ℝ) 1 → ∀ m', CanSend (dataset G0 t) m' →
      postMean G0 β m' ≤ postMean G0 β (dataset G0 t))
    (hle : ∀ t : ℝ × Fin 2, t.1 ∈ Set.Icc (0:ℝ) 1 → postMean G0 β (dataset G0 t) ≤ G0.θ t.2) :
    IsImitationEq G0 σ0 β := by
  refine ⟨⟨by unfold σ0; infer_instance, hbel, bayes_of β hβm h0, ?_⟩, ?_⟩
  · intro t ht
    rw [σ0_apply, Measure.dirac_apply]
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_ofPred_eq, not_not]
    exact ⟨canSend_self t ht, hopt t ht⟩
  · intro t ht
    have hout : outcomeAt G0 β (dataset G0 t) = postMean G0 β (dataset G0 t) :=
      outcome_eq β _ (canSend_self t ht) (hopt t ht)
    refine ⟨?_, ?_, ?_⟩
    · rw [σ0_apply, Measure.dirac_apply]
      have : dataset G0 t ∈ completeDatasets G0 := ⟨t.1, ht, t.2, rfl⟩
      simp [Set.indicator, this]
    · intro h
      rw [hout] at h
      exact absurd (hle t ht) (not_le.mpr h)
    · intro _
      exact σ0_apply t

/-! ### The pessimistic equilibrium `βQ` -/

lemma postMean_βQ (m : Fin 2 → ℝ) : postMean G0 βQ m = 0 := by
  rw [postMean_G0]; simp [βQ, e0]

lemma θ_nonneg (j : Fin 2) : 0 ≤ G0.θ j := by
  fin_cases j <;> simp [G0]

lemma imitEq_Q : IsImitationEq G0 σ0 βQ :=
  imitEq_of βQ (fun _ => e0_belief) (fun _ => measurable_const) (fun _ => rfl)
    (fun t _ m' _ => by rw [postMean_βQ, postMean_βQ])
    (fun t _ => by rw [postMean_βQ]; exact θ_nonneg _)

/-! ### The optimistic equilibrium `βP` -/

lemma postMean_βP (m : Fin 2 → ℝ) :
    postMean G0 βP m = if m 0 = 0 ∧ 0 < m 1 then 1 else 0 := by
  rw [postMean_G0]; unfold βP; split_ifs <;> simp [e0, e1]

lemma postMean_βP_le (m : Fin 2 → ℝ) : postMean G0 βP m ≤ 1 := by
  rw [postMean_βP]; split_ifs <;> norm_num

lemma postMean_βP_nonneg (m : Fin 2 → ℝ) : 0 ≤ postMean G0 βP m := by
  rw [postMean_βP]; split_ifs <;> norm_num

lemma βP_ds0 (μ : ℝ) : βP (dataset G0 (μ, 0)) = e0 := by
  unfold βP
  rw [if_neg]
  simp [dataset_G0_apply]

lemma imitEq_P : IsImitationEq G0 σ0 βP := by
  apply imitEq_of βP
  · intro m; unfold βP; split_ifs
    · exact e1_belief
    · exact e0_belief
  · exact measurable_βP
  · exact βP_ds0
  · rintro ⟨μ, j⟩ ht m' hm'
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · -- state 0: every feasible message has second coordinate 0
      have h1 : m' 1 = 0 := by
        have a := hm'.1 1
        have b := hm'.2 1
        simp [dataset_G0_apply] at a b
        linarith
      rw [postMean_βP m', if_neg (by simp [h1])]
      exact postMean_βP_nonneg _
    · by_cases hμ : 0 < μ
      · have : postMean G0 βP (dataset G0 (μ, 1)) = 1 := by
          rw [postMean_βP]; simp [dataset_G0_apply, hμ]
        rw [this]; exact postMean_βP_le _
      · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hμ) ht.1
        have : m' = dataset G0 (μ, 1) := by
          funext d
          have a := hm'.1 d
          have b := hm'.2 d
          simp only [Pi.zero_apply] at a
          rw [dataset_G0_apply] at b ⊢
          simp only [hμ0] at b ⊢
          split_ifs at b ⊢ <;> linarith
        rw [this]
  · rintro ⟨μ, j⟩ ht
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [postMean_βP, if_neg (by simp [dataset_G0_apply])]; simp [G0]
    · refine (postMean_βP_le _).trans ?_
      simp [G0]

/-! ### The two equilibria have different outcomes -/

lemma uhat_P_half : uhat G0 βP 1 (1/2) = 1 := by
  have ht : ((1:ℝ)/2, (1 : Fin 2)).1 ∈ Set.Icc (0:ℝ) 1 := by norm_num
  unfold uhat
  rw [outcome_eq βP _ (canSend_self _ ht) (fun m' _ => by
    rw [show postMean G0 βP (dataset G0 (1/2, 1)) = 1 by
      rw [postMean_βP]; simp [dataset_G0_apply]]
    exact postMean_βP_le _)]
  rw [postMean_βP]; simp [dataset_G0_apply]

lemma uhat_Q (j : Fin 2) (μ : ℝ) (hμ : μ ∈ Set.Icc (0:ℝ) 1) : uhat G0 βQ j μ = 0 := by
  unfold uhat
  rw [outcome_eq βQ _ (canSend_self (μ, j) hμ) (fun m' _ => by rw [postMean_βQ, postMean_βQ]),
    postMean_βQ]

end SelDisclosure.CE



open MeasureTheory ProbabilityTheory Filter Topology
open SelDisclosure SelDisclosure.CE

namespace SelDisclosure.CE

/-- The CDF of the data mass. -/
noncomputable def F (x : ℝ) : ℝ := ∫ μ in Set.Iic x, gfun μ

lemma F_mono {x y : ℝ} (h : x ≤ y) : F x ≤ F y :=
  setIntegral_mono_set gfun_integrable.integrableOn (ae_of_all _ fun z => gfun_nonneg z)
    (Set.Iic_subset_Iic.mpr h).eventuallyLE

lemma F_nonneg (x : ℝ) : 0 ≤ F x := setIntegral_nonneg measurableSet_Iic fun z _ => gfun_nonneg z

lemma F_one : F 1 = 1 := by
  rw [F, setIntegral_eq_integral_of_forall_compl_eq_zero, gfun_total]
  intro x hx
  exact gfun_support x (fun h => hx h.2)

/-- `G_N`: the law of the number of observations, the increments of `F` on the grid `i/N`. -/
noncomputable def GNf (N i : ℕ) : ℝ :=
  if i ≤ N then F ((i : ℝ) / N) - (if i = 0 then 0 else F (((i - 1 : ℕ) : ℝ) / N)) else 0

lemma GNf_partial (N : ℕ) : ∀ n ≤ N, ∑ i ∈ Finset.range (n + 1), GNf N i = F ((n : ℝ) / N) := by
  intro n
  induction n with
  | zero => intro _; simp [GNf]
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ, ih (by omega), GNf, if_pos hn, if_neg (by omega)]
    simp

lemma GNf_nonneg (N i : ℕ) : 0 ≤ GNf N i := by
  unfold GNf
  split_ifs with h1 h2
  · simpa using F_nonneg _
  · rw [sub_nonneg]; apply F_mono
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.sub_le i 1
  · exact le_refl _

lemma GNf_law (N : ℕ) (hN : 1 ≤ N) : IsDataCountLaw N (GNf N) := by
  refine ⟨GNf_nonneg N, fun n hn => by simp [GNf, not_le.mpr hn], ?_⟩
  rw [GNf_partial N N le_rfl, div_self (by exact_mod_cast (by omega : N ≠ 0)), F_one]

lemma GNf_limit : IsLimitGame G0 GNf := by
  intro ε hε
  refine ⟨1, fun N hN j n hn => ?_⟩
  rw [GNf_partial N n hn]
  simp only [G0, F, sub_self, abs_zero]
  exact hε

/-- Truthful finite strategy. -/
def σT : (Fin 2 → ℕ) → (Fin 2 → ℕ) → ℝ := fun c m => if m = c then 1 else 0
/-- Pessimistic finite beliefs. -/
def βT : (Fin 2 → ℕ) → Fin 2 → ℝ := fun _ => e0

lemma postMean_βT (m : Fin 2 → ℕ) : postMean G0 βT m = 0 := by
  simp [postMean, G0, Fin.sum_univ_two, βT, e0]

lemma σT_strat (N : ℕ) : IsFinStrategy N σT := by
  intro c hc
  refine ⟨fun m => by unfold σT; split_ifs <;> norm_num, fun m hm => ?_, ?_⟩
  · unfold σT at hm; split_ifs at hm with h
    · exact h ▸ le_refl _
    · exact absurd rfl hm
  · simp [σT, Finset.sum_ite_eq', hc]

lemma σT_bayes (N : ℕ) (GN : ℕ → ℝ) : FinBayesConsistent G0 N GN σT βT := by
  intro m hm _ j
  have h1 : ∀ c, finWeight G0 GN c 1 = 0 := by intro c; simp [finWeight, G0]
  simp only [σT, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hm, if_true]
  rw [finPrior, Fin.sum_univ_two, h1]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · simp [βT, e0]
  · simp [βT, e0, h1]

lemma truthLeaning (N : ℕ) (GN : ℕ → ℝ) : IsTruthLeaning G0 N GN σT βT := by
  refine ⟨⟨σT_strat N, fun _ _ => e0_belief, σT_bayes N GN, fun c _ m _ m' _ => by
    rw [postMean_βT, postMean_βT]⟩, ?_⟩
  refine ⟨fun n _ => 1 / ((n : ℝ) + 1), fun n _ => (1 / 2) * (1 / ((n : ℝ) + 1)),
    fun _ => σT, fun _ => βT, fun n c => by positivity, fun n c => ⟨by positivity, ?_⟩,
    fun c => tendsto_one_div_add_atTop_nhds_zero_nat, fun c => ?_, fun n => ?_,
    fun c _ m _ => tendsto_const_nhds, fun m _ j => tendsto_const_nhds⟩
  · have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    rw [mul_zero] at this
    exact this
  · refine ⟨σT_strat N, fun _ _ => e0_belief, σT_bayes N GN, σT, σT_strat N, ?_, ?_⟩
    · intro c _ m; by_cases h : m = c <;> simp [σT, h]
    · intro c _ m hm m' _
      rw [postMean_βT, postMean_βT]
      unfold σT at hm
      split_ifs at hm with h
      · subst h
        rw [if_pos rfl]
        split_ifs
        · exact le_rfl
        · simp only [zero_add]; positivity
      · exact absurd rfl hm

lemma finOutcome_βT (N : ℕ) (x : Fin 2 → ℝ) : finOutcome G0 N βT x = 0 := by
  unfold finOutcome
  apply le_antisymm
  · apply Real.sSup_nonpos
    rintro _ ⟨m, _, rfl⟩
    rw [postMean_βT]
  · apply Real.sSup_nonneg
    rintro _ ⟨m, _, rfl⟩
    rw [postMean_βT]

lemma outcome_P_half : outcomeAt G0 βP (dataset G0 ((1:ℝ)/2, 1)) = 1 := uhat_P_half

end SelDisclosure.CE

theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (GN : ℕ → ℕ → ℝ) (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β),
    TendstoUniformlyOn (fun N (t : ℝ × Fin J) => finOutcome G N (βN N) (dataset G t))
      (fun t => outcomeAt G β (dataset G t)) atTop {t | t.1 ∈ Set.Icc (0 : ℝ) 1}) := by
  intro H
  have h := H G0 G0_mainText GNf GNf_law GNf_limit (fun _ => σT) (fun _ => βT)
    (fun N _ => truthLeaning N (GNf N)) σ0 βP imitEq_P
  rw [Metric.tendstoUniformlyOn_iff] at h
  obtain ⟨N, hN⟩ := (h (1/2) (by norm_num)).exists
  have := hN ((1:ℝ)/2, 1) (by norm_num)
  rw [outcome_P_half, finOutcome_βT] at this
  norm_num at this


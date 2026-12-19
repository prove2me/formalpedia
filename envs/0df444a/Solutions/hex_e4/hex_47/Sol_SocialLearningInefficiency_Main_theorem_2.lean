-- Prove2me | solution 1 for SocialLearningInefficiency.Main.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:51:24.096495+00:00
-- url     : https://prove2.me/submissions/8b12ea90-4c38-4a34-8e11-e01dbbe84f7e

import Definitions.hex_80.hex_56.Def_SocialLearningInefficiency_Main_EfficientLearning
import Definitions.hex_e6.hex_d8.Def_SocialLearningInefficiency_Main_BudgetExpenditure
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular
import Theorems.hex_46.hex_ea.Thm_SocialLearningInefficiency_Main_lemma_3
import Definitions.hex_2b.hex_64.Def_SocialLearningInefficiency_Main_TheoremTwoConstruction
import Definitions.hex_a4.hex_de.Def_SocialLearningInefficiency_Main_BeliefUpdates
import Theorems.hex_13.hex_dc.Thm_SocialLearningInefficiency_Main_lemma_6
import Definitions.hex_9f.hex_07.Def_SocialLearningInefficiency_Main_FullDisclosure


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional law indexed by the state (`true = h`). -/
def law (m : Model Ω) (θ : Bool) : Measure Ω := if θ then m.highLaw else m.lowLaw

/-- Conditional CDF indexed by the state. -/
def cdf (m : Model Ω) (θ : Bool) : ℝ → ℝ := if θ then highCDF m else lowCDF m

instance law_prob (m : Model Ω) (θ : Bool) : IsProbabilityMeasure (law m θ) := by
  cases θ
  · exact m.low_probability
  · exact m.high_probability

lemma cdf_eq (m : Model Ω) (θ : Bool) (x : ℝ) :
    cdf m θ x = (law m θ {ω | m.privateBelief 0 ω ≤ x}).toReal := by
  cases θ <;> rfl

lemma iid (m : Model Ω) (θ : Bool) : ConditionallyIID (law m θ) m.privateBelief := by
  cases θ
  · exact m.iid_low
  · exact m.iid_high

lemma cdf_mono (m : Model Ω) (θ : Bool) : Monotone (cdf m θ) := by
  intro x y h
  rw [cdf_eq, cdf_eq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => le_trans hω h)

lemma cdf_nonneg (m : Model Ω) (θ : Bool) (x : ℝ) : 0 ≤ cdf m θ x := by
  rw [cdf_eq]; exact ENNReal.toReal_nonneg

lemma cdf_le_one (m : Model Ω) (θ : Bool) (x : ℝ) : cdf m θ x ≤ 1 := by
  rw [cdf_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma cdf_measurable (m : Model Ω) (θ : Bool) : Measurable (cdf m θ) :=
  (cdf_mono m θ).measurable

lemma cdf_cont {m : Model Ω} (hc : ContinuousPrivateCDFs m) (θ : Bool) :
    Continuous (cdf m θ) := by
  cases θ
  · exact hc.2
  · exact hc.1

lemma measure_le (m : Model Ω) (θ : Bool) (n : ℕ) (x : ℝ) :
    law m θ {ω | m.privateBelief n ω ≤ x} = ENNReal.ofReal (cdf m θ x) := by
  rw [(iid m θ).2.1 n x, cdf_eq, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma measure_lt {m : Model Ω} (hc : ContinuousPrivateCDFs m) (θ : Bool) (n : ℕ) (x : ℝ) :
    law m θ {ω | m.privateBelief n ω < x} = ENNReal.ofReal (cdf m θ x) := by
  set v := (law m θ {ω | m.privateBelief n ω < x}).toReal with hv
  have hup : v ≤ cdf m θ x := by
    have := measure_le m θ n x
    rw [hv]
    apply ENNReal.toReal_le_of_le_ofReal (cdf_nonneg _ _ _)
    rw [← this]
    exact measure_mono fun ω hω => by simp only [mem_setOf_eq] at hω ⊢; linarith
  have hlow : ∀ ε > 0, cdf m θ (x - ε) ≤ v := by
    intro ε hε
    rw [hv, ← ENNReal.toReal_ofReal (cdf_nonneg m θ (x - ε)), ← measure_le m θ n]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun ω hω => by simp only [mem_setOf_eq] at hω ⊢; linarith)
  have ht : Tendsto (fun ε => cdf m θ (x - ε)) (𝓝[>] 0) (𝓝 (cdf m θ x)) := by
    have : Tendsto (fun ε : ℝ => x - ε) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun ε : ℝ => x - ε) (𝓝 0) (𝓝 (x - 0)) :=
        ((continuous_const.sub continuous_id).tendsto (0:ℝ))
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact ((cdf_cont hc θ).tendsto x).comp this
  have hge : cdf m θ x ≤ v :=
    le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hlow ε hε)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law m θ) _), ← hv, le_antisymm hup hge]

lemma measure_ge {m : Model Ω} (hc : ContinuousPrivateCDFs m) (θ : Bool) (n : ℕ) (x : ℝ) :
    law m θ {ω | x ≤ m.privateBelief n ω} = ENNReal.ofReal (1 - cdf m θ x) := by
  have hs : {ω | x ≤ m.privateBelief n ω} = {ω | m.privateBelief n ω < x}ᶜ := by
    ext ω; simp
  rw [hs, prob_compl_eq_one_sub (measurableSet_lt ((iid m θ).1 n) measurable_const),
    measure_lt hc, ENNReal.ofReal_sub _ (cdf_nonneg _ _ _), ENNReal.ofReal_one]

/-! ### σ-algebras -/

variable {m : Model Ω} {p : DisclosurePolicy m} {τ : TransferScheme}

set_option warn.classDefReducibility false in
/-- The σ-algebra before the action at time `n`: history plus current disclosure. -/
def before (r : Process m p τ) (n : ℕ) : MeasurableSpace Ω :=
  plannerHistory p r.action n ⊔ MeasurableSpace.comap (p.socialBelief n) inferInstance

lemma history_le (r : Process m p τ) (n : ℕ) :
    plannerHistory p r.action n ≤ ‹MeasurableSpace Ω› := by
  unfold plannerHistory
  refine iSup₂_le fun k _ => sup_le ?_ ?_
  · exact (r.measurable_action k).comap_le
  · exact (p.measurable_social k).comap_le

lemma before_le (r : Process m p τ) (n : ℕ) : before r n ≤ ‹MeasurableSpace Ω› :=
  sup_le (history_le r n) (p.measurable_social n).comap_le

lemma history_le_before (r : Process m p τ) (n : ℕ) :
    plannerHistory p r.action n ≤ before r n := le_sup_left

lemma history_succ (r : Process m p τ) (n : ℕ) :
    plannerHistory p r.action (n + 1) = before r n ⊔
      MeasurableSpace.comap (r.action n) inferInstance := by
  unfold before plannerHistory
  rw [Finset.range_add_one, Finset.iSup_insert]
  rw [sup_comm, sup_assoc, sup_comm (MeasurableSpace.comap (p.socialBelief n) _)]

lemma before_le_history_succ (r : Process m p τ) (n : ℕ) :
    before r n ≤ plannerHistory p r.action (n + 1) := by
  rw [history_succ]; exact le_sup_left

lemma history_mono (r : Process m p τ) : Monotone (plannerHistory p r.action) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (history_le_before r n).trans (before_le_history_succ r n)

lemma social_meas_before (r : Process m p τ) (n : ℕ) :
    Measurable[before r n] (p.socialBelief n) :=
  Measurable.of_comap_le le_sup_right

lemma action_meas_succ (r : Process m p τ) (n : ℕ) :
    Measurable[plannerHistory p r.action (n + 1)] (r.action n) := by
  rw [history_succ]; exact Measurable.of_comap_le le_sup_right

lemma social_meas_succ (r : Process m p τ) (n : ℕ) :
    Measurable[plannerHistory p r.action (n + 1)] (p.socialBelief n) :=
  (social_meas_before r n).mono (before_le_history_succ r n) le_rfl

lemma cutoff_meas' {mΩ : MeasurableSpace Ω} {ν : Ω → ℝ}
    (τ : TransferScheme) (n : ℕ) (hν : Measurable[mΩ] ν) :
    Measurable[mΩ] (fun ω => privateBeliefCutoff (ν ω) (τ.offer n (ν ω))) := by
  have ht := (τ.measurable_offer n).comp hν
  exact ((measurable_const.sub hν).mul (measurable_const.sub ht)).div
    ((hν.mul (measurable_const.add ht)).add ((measurable_const.sub hν).mul (measurable_const.sub ht)))

lemma cutoff_meas_before (r : Process m p τ) (n : ℕ) :
    Measurable[before r n] (realizedCutoff p τ n) :=
  cutoff_meas' τ n (social_meas_before r n)

lemma indep_before (r : Process m p τ) (θ : Bool) (n : ℕ) :
    Indep (MeasurableSpace.comap (m.privateBelief n) inferInstance) (before r n) (law m θ) := by
  cases θ
  · exact r.private_independent_low n
  · exact r.private_independent_high n

/-- Core conditioning identity: the current private belief is independent of everything
measurable before the action. -/
theorem lintegral_private {β : Type*} [MeasurableSpace β] (r : Process m p τ) (θ : Bool)
    (n : ℕ) (Y : Ω → β) (hY : Measurable[before r n] Y) (F : ℝ × β → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ ω, F (m.privateBelief n ω, Y ω) ∂law m θ =
      ∫⁻ ω, ∫⁻ x, F (x, Y ω) ∂((law m θ).map (m.privateBelief n)) ∂law m θ := by
  have hYm : Measurable Y := hY.mono (before_le r n) le_rfl
  have hq : Measurable (m.privateBelief n) := (iid m θ).1 n
  have hind : IndepFun (m.privateBelief n) Y (law m θ) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_before r θ n) hY.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hq.aemeasurable
    hYm.aemeasurable).1 hind
  rw [← lintegral_map hF (hq.prodMk hYm), hmap, lintegral_prod_symm _ hF.aemeasurable,
    lintegral_map _ hYm]
  exact hF.lintegral_prod_left'

/-- The low action happens exactly when the private belief is below the cutoff. -/
lemma action_false_iff (r : Process m p τ) (n : ℕ) (ω : Ω) :
    r.action n ω = false ↔ m.privateBelief n ω < realizedCutoff p τ n ω := by
  rw [r.rational_action]; simp

lemma action_true_iff (r : Process m p τ) (n : ℕ) (ω : Ω) :
    r.action n ω = true ↔ realizedCutoff p τ n ω ≤ m.privateBelief n ω := by
  rw [r.rational_action]; simp

/-- Conditioning formula for a function of the action and of a `before`-measurable variable. -/
theorem lintegral_action {β : Type*} [MeasurableSpace β] (hc : ContinuousPrivateCDFs m)
    (r : Process m p τ) (θ : Bool) (n : ℕ) (Y : Ω → β) (hY : Measurable[before r n] Y)
    (g : Bool → β → ℝ≥0∞) (hg : ∀ b, Measurable (g b)) :
    ∫⁻ ω, g (r.action n ω) (Y ω) ∂law m θ =
      ∫⁻ ω, (ENNReal.ofReal (1 - cdf m θ (realizedCutoff p τ n ω)) * g true (Y ω) +
        ENNReal.ofReal (cdf m θ (realizedCutoff p τ n ω)) * g false (Y ω)) ∂law m θ := by
  let Z : Ω → ℝ × β := fun ω => (realizedCutoff p τ n ω, Y ω)
  have hZ : Measurable[before r n] Z := (cutoff_meas_before r n).prodMk hY
  let F : ℝ × (ℝ × β) → ℝ≥0∞ := fun z =>
    (Ici z.2.1).indicator 1 z.1 * g true z.2.2 + (Iio z.2.1).indicator 1 z.1 * g false z.2.2
  have hF : Measurable F := by
    have h1 : MeasurableSet {z : ℝ × (ℝ × β) | z.2.1 ≤ z.1} :=
      measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst
    have h2 : MeasurableSet {z : ℝ × (ℝ × β) | z.1 < z.2.1} :=
      measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
    have e1 : (fun z : ℝ × (ℝ × β) => (Ici z.2.1).indicator (1 : ℝ → ℝ≥0∞) z.1) =
        {z : ℝ × (ℝ × β) | z.2.1 ≤ z.1}.indicator 1 := by
      funext z; simp [Set.indicator]
    have e2 : (fun z : ℝ × (ℝ × β) => (Iio z.2.1).indicator (1 : ℝ → ℝ≥0∞) z.1) =
        {z : ℝ × (ℝ × β) | z.1 < z.2.1}.indicator 1 := by
      funext z; simp [Set.indicator]
    refine Measurable.add (Measurable.mul ?_ ((hg true).comp (measurable_snd.comp measurable_snd)))
      (Measurable.mul ?_ ((hg false).comp (measurable_snd.comp measurable_snd)))
    · rw [e1]; exact measurable_one.indicator h1
    · rw [e2]; exact measurable_one.indicator h2
  have hlhs : (fun ω => g (r.action n ω) (Y ω)) = fun ω => F (m.privateBelief n ω, Z ω) := by
    funext ω
    simp only [F, Z]
    by_cases h : realizedCutoff p τ n ω ≤ m.privateBelief n ω
    · have ha := (action_true_iff r n ω).2 h
      have h' : ¬ m.privateBelief n ω < realizedCutoff p τ n ω := not_lt.2 h
      rw [ha]; simp [Set.indicator, h, h']
    · have h' := not_le.1 h
      have ha := (action_false_iff r n ω).2 h'
      rw [ha]; simp [Set.indicator, h, h']
  rw [hlhs, lintegral_private r θ n Z hZ F hF]
  congr 1
  funext ω
  have hq : Measurable (m.privateBelief n) := (iid m θ).1 n
  simp only [F, Z]
  rw [lintegral_add_left ((measurable_one.indicator measurableSet_Ici).mul_const _),
    lintegral_mul_const _ (measurable_one.indicator measurableSet_Ici),
    lintegral_mul_const _ (measurable_one.indicator measurableSet_Iio),
    lintegral_indicator_one measurableSet_Ici, lintegral_indicator_one measurableSet_Iio,
    Measure.map_apply hq measurableSet_Ici, Measure.map_apply hq measurableSet_Iio]
  have e1 : m.privateBelief n ⁻¹' Ici (realizedCutoff p τ n ω) =
      {ω' | realizedCutoff p τ n ω ≤ m.privateBelief n ω'} := rfl
  have e2 : m.privateBelief n ⁻¹' Iio (realizedCutoff p τ n ω) =
      {ω' | m.privateBelief n ω' < realizedCutoff p τ n ω} := rfl
  rw [e1, e2, measure_ge hc, measure_lt hc]

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

/-! ### Positivity of the conditional CDFs on the open unit interval -/

/-- The four CDF values are strictly inside `(0,1)` at every interior cutoff. -/
def CDFPos (m : Model Ω) : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 →
    0 < highCDF m μ ∧ 0 < lowCDF m μ ∧ highCDF m μ < 1 ∧ lowCDF m μ < 1

lemma cdfPos_of {α : ℝ} (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m) (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) : CDFPos m := by
  obtain ⟨⟨cl, Cl, δl, hcl, -, hδl, hl⟩, ⟨ch, Ch, δh, hch, -, hδh, hh⟩⟩ :=
    lemma_3 m α hcont hbayes hsymm htail
  have hpos_h : ∀ μ, 0 < μ → 0 < highCDF m μ := by
    intro μ hμ
    set q := min μ (δh / 2)
    have hq : 0 < q := lt_min hμ (by linarith)
    have h1 := (hh q hq (lt_of_le_of_lt (min_le_right _ _) (by linarith))).1
    have h2 : highCDF m q ≤ highCDF m μ := cdf_mono m true (min_le_left _ _)
    have h3 : 0 < ch * Real.rpow q (α + 1) := mul_pos hch (Real.rpow_pos_of_pos hq _)
    linarith
  have hpos_l : ∀ μ, 0 < μ → 0 < lowCDF m μ := by
    intro μ hμ
    set q := min μ (δl / 2)
    have hq : 0 < q := lt_min hμ (by linarith)
    have h1 := (hl q hq (lt_of_le_of_lt (min_le_right _ _) (by linarith))).1
    have h2 : lowCDF m q ≤ lowCDF m μ := cdf_mono m false (min_le_left _ _)
    have h3 : 0 < cl * Real.rpow q α := mul_pos hcl (Real.rpow_pos_of_pos hq _)
    linarith
  intro μ h0 h1
  have s1 := hsymm μ ⟨h0.le, h1.le⟩
  have s2 := hsymm (1 - μ) ⟨by linarith, by linarith⟩
  simp only [sub_sub_cancel] at s2
  have a := hpos_l (1 - μ) (by linarith)
  have b := hpos_h (1 - μ) (by linarith)
  exact ⟨hpos_h μ h0, hpos_l μ h0, by linarith, by linarith⟩

lemma cdf_pos (h : CDFPos m) (θ : Bool) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    0 < cdf m θ μ ∧ cdf m θ μ < 1 := by
  obtain ⟨a, b, c, d⟩ := h μ h0 h1
  cases θ
  · exact ⟨b, d⟩
  · exact ⟨a, c⟩

/-! ### The cutoff lies in `(0,1)` -/

lemma privateBeliefCutoff_mem {ν t : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (ht : |t| < 1) :
    0 < privateBeliefCutoff ν t ∧ privateBeliefCutoff ν t < 1 := by
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have a : 0 < (1 - ν) * (1 - t) := mul_pos (by linarith) (by linarith)
  have b : 0 < ν * (1 + t) := mul_pos hν0 (by linarith)
  unfold privateBeliefCutoff
  constructor
  · exact div_pos a (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

lemma cutoff_mem (r : Process m p τ) (n : ℕ) (ω : Ω) :
    0 < realizedCutoff p τ n ω ∧ realizedCutoff p τ n ω < 1 := by
  obtain ⟨h0, h1⟩ := r.social_interior n ω
  exact privateBeliefCutoff_mem h0 h1 (τ.interior_lt_one n _ h0 h1)

/-! ### Logistic function -/

/-- The logistic function. -/
def expit (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

lemma expit_logOdds {π : ℝ} (h0 : 0 < π) (h1 : π < 1) : expit (logOdds π) = π := by
  unfold expit logOdds
  have h : 0 < π / (1 - π) := div_pos h0 (by linarith)
  rw [Real.exp_log h]
  have : (1 - π) ≠ 0 := by linarith
  field_simp
  ring

lemma expit_logOdds_add {π x y : ℝ} (h0 : 0 < π) (h1 : π < 1) (hx : 0 < x) (hy : 0 < y) :
    expit (logOdds π + Real.log (x / y)) = π * x / (π * x + (1 - π) * y) := by
  unfold expit logOdds
  have h : 0 < π / (1 - π) := div_pos h0 (by linarith)
  rw [Real.exp_add, Real.exp_log h, Real.exp_log (div_pos hx hy)]
  have : (1 - π) ≠ 0 := by linarith
  have : y ≠ 0 := hy.ne'
  field_simp
  ring

lemma measurable_logOdds : Measurable logOdds := by
  unfold logOdds; fun_prop

lemma measurable_expit : Measurable expit := by
  unfold expit; fun_prop

lemma measurable_highUpdate (m : Model Ω) : Measurable (highUpdate m) := by
  unfold highUpdate
  have h1 : Measurable (highCDF m) := cdf_measurable m true
  have h2 : Measurable (lowCDF m) := cdf_measurable m false
  exact Real.measurable_log.comp ((measurable_const.sub h1).div (measurable_const.sub h2))

lemma measurable_lowUpdate (m : Model Ω) : Measurable (lowUpdate m) := by
  unfold lowUpdate
  have h1 : Measurable (highCDF m) := cdf_measurable m true
  have h2 : Measurable (lowCDF m) := cdf_measurable m false
  exact Real.measurable_log.comp (h1.div h2)

/-- The update applied after action `b` at cutoff `μ`. -/
def update (m : Model Ω) (b : Bool) (μ : ℝ) : ℝ := if b then highUpdate m μ else lowUpdate m μ

lemma measurable_update (m : Model Ω) (b : Bool) : Measurable (update m b) := by
  cases b
  · exact measurable_lowUpdate m
  · exact measurable_highUpdate m

lemma planner_succ (r : Process m p τ) (n : ℕ) (ω : Ω) :
    p.plannerBelief (n + 1) ω = expit (logOdds (p.plannerBelief n ω) +
      update m (r.action n ω) (realizedCutoff p τ n ω)) := by
  have h := r.planner_update n ω
  have e : update m (r.action n ω) (realizedCutoff p τ n ω) =
      (if r.action n ω then highUpdate m (realizedCutoff p τ n ω)
        else lowUpdate m (realizedCutoff p τ n ω)) := by
    unfold update; cases r.action n ω <;> rfl
  rw [e, ← h, expit_logOdds (r.planner_interior _ _).1 (r.planner_interior _ _).2]

/-- The planner belief is measurable with respect to the planner history. -/
theorem planner_meas_history (r : Process m p τ) (n : ℕ) :
    Measurable[plannerHistory p r.action n] (p.plannerBelief n) := by
  induction n with
  | zero =>
    have : p.plannerBelief 0 = fun _ => 1 / 2 := funext r.planner_initial
    rw [this]; exact measurable_const
  | succ n ih =>
    have e : p.plannerBelief (n + 1) = fun ω => expit (logOdds (p.plannerBelief n ω) +
        update m (r.action n ω) (realizedCutoff p τ n ω)) := funext (planner_succ r n)
    rw [e]
    have hπ : Measurable[plannerHistory p r.action (n + 1)] (p.plannerBelief n) :=
      ih.mono (history_mono r (Nat.le_succ n)) le_rfl
    have hμ : Measurable[plannerHistory p r.action (n + 1)] (realizedCutoff p τ n) :=
      (cutoff_meas_before r n).mono (before_le_history_succ r n) le_rfl
    have ha := action_meas_succ r n
    have hU : Measurable[plannerHistory p r.action (n + 1)]
        (fun ω => update m (r.action n ω) (realizedCutoff p τ n ω)) := by
      have : (fun ω => update m (r.action n ω) (realizedCutoff p τ n ω)) =
          fun ω => if r.action n ω = true then highUpdate m (realizedCutoff p τ n ω)
            else lowUpdate m (realizedCutoff p τ n ω) := by
        funext ω; unfold update; cases r.action n ω <;> rfl
      rw [this]
      refine Measurable.ite ?_ ((measurable_highUpdate m).comp hμ)
        ((measurable_lowUpdate m).comp hμ)
      exact ha (measurableSet_singleton true)
    exact measurable_expit.comp ((measurable_logOdds.comp hπ).add hU)

lemma planner_meas_before (r : Process m p τ) (n : ℕ) :
    Measurable[before r n] (p.plannerBelief n) :=
  (planner_meas_history r n).mono (history_le_before r n) le_rfl

/-! ### Garbling in function form -/

lemma law_garbling (r : Process m p τ) (n : ℕ) : ∃ κ : Ω → Measure ℝ,
    (∀ ω, IsProbabilityMeasure (κ ω)) ∧ Measurable[plannerHistory p r.action n] κ ∧
    ∀ θ : Bool, ∀ A : Set Ω, MeasurableSet[plannerHistory p r.action n] A →
      ∀ B : Set ℝ, MeasurableSet B →
        law m θ (A ∩ p.socialBelief n ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂law m θ := by
  obtain ⟨κ, h1, h2, h3⟩ := r.disclosure_garbling n
  refine ⟨κ, h1, h2, fun θ A hA B hB => ?_⟩
  cases θ
  · exact (h3 A hA B hB).2
  · exact (h3 A hA B hB).1

/-- If `w` is measurable with respect to the planner history, integrating `w` against the
event `ν_n ∈ B` is the same as integrating it against the garbling probability of `B`. -/
theorem lintegral_garbling (r : Process m p τ) (n : ℕ) (κ : Ω → Measure ℝ)
    (hκ : Measurable[plannerHistory p r.action n] κ)
    (hg : ∀ θ : Bool, ∀ A : Set Ω, MeasurableSet[plannerHistory p r.action n] A →
      ∀ B : Set ℝ, MeasurableSet B →
        law m θ (A ∩ p.socialBelief n ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂law m θ)
    (θ : Bool) (B : Set ℝ) (hB : MeasurableSet B) (w : Ω → ℝ≥0∞)
    (hw : Measurable[plannerHistory p r.action n] w) :
    ∫⁻ ω, (p.socialBelief n ⁻¹' B).indicator w ω ∂law m θ = ∫⁻ ω, κ ω B * w ω ∂law m θ := by
  have hle : plannerHistory p r.action n ≤ ‹MeasurableSpace Ω› := history_le r n
  have hκB : Measurable[plannerHistory p r.action n] (fun ω => κ ω B) :=
    (Measure.measurable_coe hB).comp hκ
  have hS : MeasurableSet (p.socialBelief n ⁻¹' B) := p.measurable_social n hB
  have heq : ((law m θ).restrict (p.socialBelief n ⁻¹' B)).trim hle =
      ((law m θ).withDensity (fun ω => κ ω B)).trim hle := by
    refine @Measure.ext _ (plannerHistory p r.action n) _ _ (fun A hA => ?_)
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA,
      Measure.restrict_apply (hle A hA), withDensity_apply _ (hle A hA), hg θ A hA B hB]
  rw [lintegral_indicator hS, ← lintegral_trim hle hw, heq, lintegral_trim hle hw,
    lintegral_withDensity_eq_lintegral_mul _ (hκB.mono hle le_rfl) (hw.mono hle le_rfl)]
  rfl

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

/-- Likelihood-ratio property of a weight `π` on a sub-σ-algebra `𝓜`:
`∫ f (1-π) dP_h = ∫ f π dP_ℓ` for every `𝓜`-measurable `f ≥ 0`. -/
def LR {Ω : Type*} (𝓜 : MeasurableSpace Ω) [MeasurableSpace Ω] (m : Model Ω) (π : Ω → ℝ) : Prop :=
  ∀ f : Ω → ℝ≥0∞, Measurable[𝓜] f →
    ∫⁻ ω, f ω * ENNReal.ofReal (1 - π ω) ∂m.highLaw = ∫⁻ ω, f ω * ENNReal.ofReal (π ω) ∂m.lowLaw

lemma finite_withDensity_ofReal (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ)
    (hg : ∀ ω, g ω ≤ 1) : IsFiniteMeasure (μ.withDensity fun ω => ENNReal.ofReal (g ω)) := by
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂μ)
  · simp
  · exact lintegral_mono fun ω => by simpa using hg ω

/-- Passing from a generating π-system to all measurable functions. -/
theorem lr_of_generate {Ω : Type*} (𝓜 : MeasurableSpace Ω) [MeasurableSpace Ω] {m : Model Ω}
    (hle : 𝓜 ≤ ‹MeasurableSpace Ω›)
    (C : Set (Set Ω)) (hgen : 𝓜 = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (π : Ω → ℝ) (hπ : Measurable π) (hπ01 : ∀ ω, π ω ∈ Icc (0 : ℝ) 1)
    (hC : ∀ s ∈ C, ∫⁻ ω in s, ENNReal.ofReal (1 - π ω) ∂m.highLaw =
      ∫⁻ ω in s, ENNReal.ofReal (π ω) ∂m.lowLaw)
    (huniv : ∫⁻ ω, ENNReal.ofReal (1 - π ω) ∂m.highLaw = ∫⁻ ω, ENNReal.ofReal (π ω) ∂m.lowLaw) :
    LR 𝓜 m π := by
  intro f hf
  have h1 : Measurable fun ω => ENNReal.ofReal (1 - π ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hπ)
  have h2 : Measurable fun ω => ENNReal.ofReal (π ω) := ENNReal.measurable_ofReal.comp hπ
  haveI := finite_withDensity_ofReal m.highLaw (fun ω => 1 - π ω)
    (fun ω => by linarith [(hπ01 ω).1])
  haveI := finite_withDensity_ofReal m.lowLaw π (fun ω => (hπ01 ω).2)
  have heq : (m.highLaw.withDensity fun ω => ENNReal.ofReal (1 - π ω)).trim hle =
      (m.lowLaw.withDensity fun ω => ENNReal.ofReal (π ω)).trim hle := by
    refine ext_of_generate_finite (m0 := 𝓜) C hgen hpi ?_ ?_
    · intro s hs
      have hs' : MeasurableSet[𝓜] s := hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
      rw [trim_measurableSet_eq hle hs', trim_measurableSet_eq hle hs',
        withDensity_apply _ (hle s hs'), withDensity_apply _ (hle s hs')]
      exact hC s hs
    · rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ 𝓜),
        trim_measurableSet_eq hle (@MeasurableSet.univ _ 𝓜),
        withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, Measure.restrict_univ]
      exact huniv
  have hfm : Measurable f := hf.mono hle le_rfl
  calc ∫⁻ ω, f ω * ENNReal.ofReal (1 - π ω) ∂m.highLaw
      = ∫⁻ ω, f ω ∂(m.highLaw.withDensity fun ω => ENNReal.ofReal (1 - π ω)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h1 hfm]
        exact lintegral_congr fun ω => mul_comm _ _
    _ = ∫⁻ ω, f ω ∂((m.highLaw.withDensity fun ω => ENNReal.ofReal (1 - π ω)).trim hle) :=
        (lintegral_trim hle hf).symm
    _ = ∫⁻ ω, f ω ∂((m.lowLaw.withDensity fun ω => ENNReal.ofReal (π ω)).trim hle) := by
        rw [heq]
    _ = ∫⁻ ω, f ω ∂(m.lowLaw.withDensity fun ω => ENNReal.ofReal (π ω)) := lintegral_trim hle hf
    _ = ∫⁻ ω, f ω * ENNReal.ofReal (π ω) ∂m.lowLaw := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h2 hfm]
        exact lintegral_congr fun ω => mul_comm _ _

lemma planner_meas (r : Process m p τ) (n : ℕ) : Measurable (p.plannerBelief n) :=
  p.measurable_planner n

lemma planner_mem (n : ℕ) (ω : Ω) : p.plannerBelief n ω ∈ Icc (0 : ℝ) 1 := p.planner_range n ω

/-- Base case. -/
theorem lr_zero (r : Process m p τ) : LR (plannerHistory p r.action 0) m (p.plannerBelief 0) := by
  have h0 : plannerHistory p r.action 0 = MeasurableSpace.generateFrom ∅ := by
    rw [MeasurableSpace.generateFrom_empty]; simp [plannerHistory]
  refine lr_of_generate _ (history_le r 0) ∅ h0 (by simp [IsPiSystem]) _ (p.measurable_planner 0)
    (planner_mem 0) (by simp) ?_
  have e : ∀ ω, p.plannerBelief 0 ω = 1 / 2 := r.planner_initial
  simp only [e]
  norm_num

/-- Step: from the history to the history plus the current disclosure. -/
theorem lr_before (r : Process m p τ) (n : ℕ)
    (h : LR (plannerHistory p r.action n) m (p.plannerBelief n)) :
    LR (before r n) m (p.plannerBelief n) := by
  obtain ⟨κ, -, hκ, hg⟩ := law_garbling r n
  let C : Set (Set Ω) := {s | ∃ G B, MeasurableSet[plannerHistory p r.action n] G ∧
    MeasurableSet B ∧ s = G ∩ p.socialBelief n ⁻¹' B}
  have hpi : IsPiSystem C := by
    rintro s ⟨G, B, hG, hB, rfl⟩ t ⟨G', B', hG', hB', rfl⟩ -
    refine ⟨G ∩ G', B ∩ B', hG.inter hG', hB.inter hB', ?_⟩
    ext ω; simp only [mem_inter_iff, mem_preimage]; tauto
  have hgen : before r n = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine sup_le (fun G hG => MeasurableSpace.measurableSet_generateFrom
        ⟨G, univ, hG, MeasurableSet.univ, by simp⟩) ?_
      intro s hs
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ, B, MeasurableSet.univ, hB, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨G, B, hG, hB, rfl⟩
      exact (history_le_before r n G hG).inter ((social_meas_before r n) hB)
  have hπH := planner_meas_history r n
  refine lr_of_generate _ (before_le r n) C hgen hpi _ (p.measurable_planner n)
    (planner_mem n) ?_ ?_
  · rintro s ⟨G, B, hG, hB, rfl⟩
    have key : ∀ (θ : Bool) (w : Ω → ℝ≥0∞), Measurable[plannerHistory p r.action n] w →
        ∫⁻ ω in G ∩ p.socialBelief n ⁻¹' B, w ω ∂law m θ =
          ∫⁻ ω, G.indicator (fun ω => κ ω B) ω * w ω ∂law m θ := by
      intro θ w hw
      have hGm : MeasurableSet G := history_le r n G hG
      rw [← lintegral_indicator (hGm.inter (p.measurable_social n hB)),
        Set.inter_comm G, ← Set.indicator_indicator]
      rw [lintegral_garbling r n κ hκ hg θ B hB _ ((hw.indicator hG))]
      apply lintegral_congr; intro ω
      by_cases hω : ω ∈ G <;> simp [hω]
    have hw1 : Measurable[plannerHistory p r.action n]
        (fun ω => ENNReal.ofReal (1 - p.plannerBelief n ω)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hπH)
    have hw2 : Measurable[plannerHistory p r.action n]
        (fun ω => ENNReal.ofReal (p.plannerBelief n ω)) := ENNReal.measurable_ofReal.comp hπH
    have k1 := key true _ hw1
    have k2 := key false _ hw2
    simp only [law, if_true, Bool.false_eq_true, if_false] at k1 k2
    rw [k1, k2]
    exact h _ (((Measure.measurable_coe hB).comp hκ).indicator hG)
  · simpa using h 1 measurable_const

/-- The ratio `XY/(πX+(1-π)Y)` appearing in the Bayes update. -/
def kRatio (X Y π : ℝ) : ℝ := X * Y / (π * X + (1 - π) * Y)

lemma bayes_alg_h {π X Y : ℝ} (h0 : 0 < π) (h1 : π < 1) (hX : 0 < X) (hY : 0 < Y) :
    ENNReal.ofReal X * ENNReal.ofReal (1 - expit (logOdds π + Real.log (X / Y))) =
      ENNReal.ofReal (kRatio X Y π) * ENNReal.ofReal (1 - π) := by
  rw [expit_logOdds_add h0 h1 hX hY]
  have hD : 0 < π * X + (1 - π) * Y := by nlinarith
  have e : 1 - π * X / (π * X + (1 - π) * Y) = (1 - π) * Y / (π * X + (1 - π) * Y) := by
    field_simp; ring
  rw [e, ← ENNReal.ofReal_mul hX.le, ← ENNReal.ofReal_mul (by unfold kRatio; positivity)]
  congr 1
  unfold kRatio
  field_simp

lemma bayes_alg_l {π X Y : ℝ} (h0 : 0 < π) (h1 : π < 1) (hX : 0 < X) (hY : 0 < Y) :
    ENNReal.ofReal Y * ENNReal.ofReal (expit (logOdds π + Real.log (X / Y))) =
      ENNReal.ofReal (kRatio X Y π) * ENNReal.ofReal π := by
  rw [expit_logOdds_add h0 h1 hX hY]
  have hD : 0 < π * X + (1 - π) * Y := by nlinarith
  rw [← ENNReal.ofReal_mul hY.le, ← ENNReal.ofReal_mul (by unfold kRatio; positivity)]
  congr 1
  unfold kRatio
  field_simp

/-- Step: from history plus disclosure to the next history. -/
theorem lr_succ (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ) (n : ℕ)
    (h : LR (before r n) m (p.plannerBelief n)) :
    LR (plannerHistory p r.action (n + 1)) m (p.plannerBelief (n + 1)) := by
  let C : Set (Set Ω) := {s | ∃ G S, MeasurableSet[before r n] G ∧ s = G ∩ r.action n ⁻¹' S}
  have hpi : IsPiSystem C := by
    rintro s ⟨G, S, hG, rfl⟩ t ⟨G', S', hG', rfl⟩ -
    refine ⟨G ∩ G', S ∩ S', hG.inter hG', ?_⟩
    ext ω; simp only [mem_inter_iff, mem_preimage]; tauto
  have hgen : plannerHistory p r.action (n + 1) = MeasurableSpace.generateFrom C := by
    rw [history_succ]
    apply le_antisymm
    · refine sup_le (fun G hG => MeasurableSpace.measurableSet_generateFrom
        ⟨G, univ, hG, by rw [Set.preimage_univ, Set.inter_univ]⟩) ?_
      intro s hs
      obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
      exact MeasurableSpace.measurableSet_generateFrom ⟨univ, S, MeasurableSet.univ, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨G, S, hG, rfl⟩
      refine MeasurableSet.inter (le_sup_left (a := before r n) G hG) ?_
      exact le_sup_right (b := MeasurableSpace.comap (r.action n) inferInstance) _
        ⟨S, MeasurableSet.of_discrete, rfl⟩
  let Φ : ℝ → Bool → ℝ → ℝ := fun π b μ => expit (logOdds π + update m b μ)
  have hΦ : ∀ b, Measurable fun y : ℝ × ℝ => Φ y.1 b y.2 := fun b =>
    measurable_expit.comp ((measurable_logOdds.comp measurable_fst).add
      ((measurable_update m b).comp measurable_snd))
  have hC : ∀ s ∈ C, ∫⁻ ω in s, ENNReal.ofReal (1 - p.plannerBelief (n + 1) ω) ∂m.highLaw =
      ∫⁻ ω in s, ENNReal.ofReal (p.plannerBelief (n + 1) ω) ∂m.lowLaw := by
    rintro s ⟨G, S, hG, rfl⟩
    have hGm : MeasurableSet G := before_le r n G hG
    have hSm : MeasurableSet (G ∩ r.action n ⁻¹' S) :=
      hGm.inter (r.measurable_action n MeasurableSet.of_discrete)
    let w : Ω → ℝ≥0∞ := G.indicator 1
    have hw : Measurable[before r n] w :=
      (measurable_const : Measurable[before r n] (fun _ : Ω => (1 : ℝ≥0∞))).indicator hG
    let Y : Ω → ℝ≥0∞ × ℝ × ℝ := fun ω => (w ω, p.plannerBelief n ω, realizedCutoff p τ n ω)
    have hY : Measurable[before r n] Y :=
      hw.prodMk ((planner_meas_before r n).prodMk (cutoff_meas_before r n))
    let gh : Bool → ℝ≥0∞ × ℝ × ℝ → ℝ≥0∞ := fun b y =>
      y.1 * S.indicator 1 b * ENNReal.ofReal (1 - Φ y.2.1 b y.2.2)
    let gl : Bool → ℝ≥0∞ × ℝ × ℝ → ℝ≥0∞ := fun b y =>
      y.1 * S.indicator 1 b * ENNReal.ofReal (Φ y.2.1 b y.2.2)
    have hgh : ∀ b, Measurable (gh b) := fun b =>
      (measurable_fst.mul measurable_const).mul (ENNReal.measurable_ofReal.comp
        (measurable_const.sub ((hΦ b).comp measurable_snd)))
    have hgl : ∀ b, Measurable (gl b) := fun b =>
      (measurable_fst.mul measurable_const).mul (ENNReal.measurable_ofReal.comp
        ((hΦ b).comp measurable_snd))
    have hind : ∀ (f : ℝ → ℝ≥0∞) (ω : Ω), (G ∩ r.action n ⁻¹' S).indicator
        (fun ω => f (p.plannerBelief (n + 1) ω)) ω =
        w ω * S.indicator 1 (r.action n ω) *
          f (Φ (p.plannerBelief n ω) (r.action n ω) (realizedCutoff p τ n ω)) := by
      intro f ω
      have e := planner_succ r n ω
      by_cases h1 : ω ∈ G <;> by_cases h2 : r.action n ω ∈ S <;>
        simp [w, Set.indicator, h1, h2, e, Φ]
    have eh : ∫⁻ ω in G ∩ r.action n ⁻¹' S, ENNReal.ofReal (1 - p.plannerBelief (n + 1) ω)
        ∂m.highLaw = ∫⁻ ω, gh (r.action n ω) (Y ω) ∂law m true := by
      rw [← lintegral_indicator hSm]
      exact lintegral_congr fun ω => hind (fun x => ENNReal.ofReal (1 - x)) ω
    have el : ∫⁻ ω in G ∩ r.action n ⁻¹' S, ENNReal.ofReal (p.plannerBelief (n + 1) ω)
        ∂m.lowLaw = ∫⁻ ω, gl (r.action n ω) (Y ω) ∂law m false := by
      rw [← lintegral_indicator hSm]
      exact lintegral_congr fun ω => hind (fun x => ENNReal.ofReal x) ω
    rw [eh, el, lintegral_action hc r true n Y hY gh hgh,
      lintegral_action hc r false n Y hY gl hgl]
    let K : Ω → ℝ≥0∞ := fun ω => w ω *
      (S.indicator 1 true * ENNReal.ofReal (kRatio (1 - highCDF m (realizedCutoff p τ n ω))
        (1 - lowCDF m (realizedCutoff p τ n ω)) (p.plannerBelief n ω)) +
      S.indicator 1 false * ENNReal.ofReal (kRatio (highCDF m (realizedCutoff p τ n ω))
        (lowCDF m (realizedCutoff p τ n ω)) (p.plannerBelief n ω)))
    have hK : Measurable[before r n] K := by
      have hF1 : Measurable (highCDF m) := cdf_measurable m true
      have hF2 : Measurable (lowCDF m) := cdf_measurable m false
      have hμ := cutoff_meas_before r n
      have hπ := planner_meas_before r n
      have hk : Measurable fun z : ℝ × ℝ × ℝ => kRatio z.1 z.2.1 z.2.2 := by
        unfold kRatio; fun_prop
      have k1 : Measurable[before r n] fun ω => kRatio (1 - highCDF m (realizedCutoff p τ n ω))
          (1 - lowCDF m (realizedCutoff p τ n ω)) (p.plannerBelief n ω) :=
        hk.comp ((measurable_const.sub (hF1.comp hμ)).prodMk
          ((measurable_const.sub (hF2.comp hμ)).prodMk hπ))
      have k2 : Measurable[before r n] fun ω => kRatio (highCDF m (realizedCutoff p τ n ω))
          (lowCDF m (realizedCutoff p τ n ω)) (p.plannerBelief n ω) :=
        hk.comp ((hF1.comp hμ).prodMk ((hF2.comp hμ).prodMk hπ))
      exact hw.mul ((measurable_const.mul (ENNReal.measurable_ofReal.comp k1)).add
        (measurable_const.mul (ENNReal.measurable_ofReal.comp k2)))
    have ph : ∀ ω, ENNReal.ofReal (1 - cdf m true (realizedCutoff p τ n ω)) * gh true (Y ω) +
        ENNReal.ofReal (cdf m true (realizedCutoff p τ n ω)) * gh false (Y ω) =
        K ω * ENNReal.ofReal (1 - p.plannerBelief n ω) := by
      intro ω
      obtain ⟨μ0, μ1⟩ := cutoff_mem r n ω
      obtain ⟨a, b, c, d⟩ := hpos _ μ0 μ1
      obtain ⟨π0, π1⟩ := r.planner_interior n ω
      have A := bayes_alg_h π0 π1 (sub_pos.2 c) (sub_pos.2 d)
      have B := bayes_alg_h π0 π1 a b
      simp only [gh, Y, Φ, update, cdf, if_true, Bool.false_eq_true, if_false, highUpdate,
        lowUpdate, K] at A B ⊢
      calc _ = w ω * S.indicator 1 true * (ENNReal.ofReal (1 - highCDF m (realizedCutoff p τ n ω)) *
            ENNReal.ofReal (1 - expit (logOdds (p.plannerBelief n ω) + Real.log
              ((1 - highCDF m (realizedCutoff p τ n ω)) / (1 - lowCDF m (realizedCutoff p τ n ω))))))
            + w ω * S.indicator 1 false * (ENNReal.ofReal (highCDF m (realizedCutoff p τ n ω)) *
            ENNReal.ofReal (1 - expit (logOdds (p.plannerBelief n ω) + Real.log
              (highCDF m (realizedCutoff p τ n ω) / lowCDF m (realizedCutoff p τ n ω))))) := by ring
        _ = _ := by rw [A, B]; ring
    have pl : ∀ ω, ENNReal.ofReal (1 - cdf m false (realizedCutoff p τ n ω)) * gl true (Y ω) +
        ENNReal.ofReal (cdf m false (realizedCutoff p τ n ω)) * gl false (Y ω) =
        K ω * ENNReal.ofReal (p.plannerBelief n ω) := by
      intro ω
      obtain ⟨μ0, μ1⟩ := cutoff_mem r n ω
      obtain ⟨a, b, c, d⟩ := hpos _ μ0 μ1
      obtain ⟨π0, π1⟩ := r.planner_interior n ω
      have A := bayes_alg_l π0 π1 (sub_pos.2 c) (sub_pos.2 d)
      have B := bayes_alg_l π0 π1 a b
      simp only [gl, Y, Φ, update, cdf, if_true, Bool.false_eq_true, if_false, highUpdate,
        lowUpdate, K] at A B ⊢
      calc _ = w ω * S.indicator 1 true * (ENNReal.ofReal (1 - lowCDF m (realizedCutoff p τ n ω)) *
            ENNReal.ofReal (expit (logOdds (p.plannerBelief n ω) + Real.log
              ((1 - highCDF m (realizedCutoff p τ n ω)) / (1 - lowCDF m (realizedCutoff p τ n ω))))))
            + w ω * S.indicator 1 false * (ENNReal.ofReal (lowCDF m (realizedCutoff p τ n ω)) *
            ENNReal.ofReal (expit (logOdds (p.plannerBelief n ω) + Real.log
              (highCDF m (realizedCutoff p τ n ω) / lowCDF m (realizedCutoff p τ n ω))))) := by ring
        _ = _ := by rw [A, B]; ring
    rw [lintegral_congr ph, lintegral_congr pl]
    exact h K hK
  refine lr_of_generate _ (history_le r (n + 1)) C hgen hpi _ (p.measurable_planner (n + 1))
    (planner_mem (n + 1)) hC ?_
  have := hC univ ⟨univ, univ, MeasurableSet.univ, by rw [Set.preimage_univ, Set.inter_univ]⟩
  simpa using this

/-- The likelihood-ratio identity at every time, on the history and on history plus disclosure. -/
theorem lr_all (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ) (n : ℕ) :
    LR (plannerHistory p r.action n) m (p.plannerBelief n) ∧
      LR (before r n) m (p.plannerBelief n) := by
  induction n with
  | zero => exact ⟨lr_zero r, lr_before r 0 (lr_zero r)⟩
  | succ n ih =>
    have h := lr_succ hpos hc r n ih.2
    exact ⟨h, lr_before r (n + 1) h⟩

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

lemma lintegral_prior (m : Model Ω) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂priorLaw m = 2⁻¹ * (∫⁻ ω, f ω ∂m.highLaw + ∫⁻ ω, f ω ∂m.lowLaw) := by
  rw [priorLaw, lintegral_smul_measure, lintegral_add_measure, smul_eq_mul]

instance prior_prob (m : Model Ω) : IsProbabilityMeasure (priorLaw m) := by
  constructor
  simp [priorLaw, measure_univ]
  exact ENNReal.inv_two_add_inv_two

lemma ofReal_add_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ENNReal.ofReal x + ENNReal.ofReal (1 - x) = 1 := by
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp

/-- Bayes plausibility, complementary form. -/
lemma bp_compl (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (1 - p.plannerBelief n ω) ∂priorLaw m =
      ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (1 - p.socialBelief n ω) ∂priorLaw m := by
  have hS : MeasurableSet (p.socialBelief n ⁻¹' A) := p.measurable_social n hA
  have hb := p.bayes_plausible n A hA
  have e1 : ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (p.plannerBelief n ω) ∂priorLaw m +
      ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (1 - p.plannerBelief n ω) ∂priorLaw m =
      priorLaw m (p.socialBelief n ⁻¹' A) := by
    rw [← lintegral_add_left (f := fun ω => ENNReal.ofReal (p.plannerBelief n ω))
      (ENNReal.measurable_ofReal.comp (p.measurable_planner n))]
    rw [← setLIntegral_one]
    apply setLIntegral_congr_fun hS
    intro ω _
    exact ofReal_add_one_sub (p.planner_range n ω).1 (p.planner_range n ω).2
  have e2 : ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (p.socialBelief n ω) ∂priorLaw m +
      ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (1 - p.socialBelief n ω) ∂priorLaw m =
      priorLaw m (p.socialBelief n ⁻¹' A) := by
    rw [← lintegral_add_left (f := fun ω => ENNReal.ofReal (p.socialBelief n ω))
      (ENNReal.measurable_ofReal.comp (p.measurable_social n))]
    rw [← setLIntegral_one]
    apply setLIntegral_congr_fun hS
    intro ω _
    exact ofReal_add_one_sub (p.social_range n ω).1 (p.social_range n ω).2
  have hfin : ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (p.socialBelief n ω) ∂priorLaw m
      ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := priorLaw m (p.socialBelief n ⁻¹' A)) (measure_ne_top _ _)
    rw [← e2]; exact le_self_add
  rw [hb, ← e2] at e1
  exact (ENNReal.add_right_inj hfin).1 e1

/-- The law of the disclosed social belief under each state: densities `2ν` and `2(1-ν)`
with respect to the uniform-prior law. -/
theorem social_posterior (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ)
    (n : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    m.highLaw (p.socialBelief n ⁻¹' B) =
        2 * ∫⁻ ω in p.socialBelief n ⁻¹' B, ENNReal.ofReal (p.socialBelief n ω) ∂priorLaw m ∧
      m.lowLaw (p.socialBelief n ⁻¹' B) =
        2 * ∫⁻ ω in p.socialBelief n ⁻¹' B, ENNReal.ofReal (1 - p.socialBelief n ω) ∂priorLaw m := by
  set S := p.socialBelief n ⁻¹' B
  have hS : MeasurableSet S := p.measurable_social n hB
  have hSb : Measurable[before r n] (S.indicator (1 : Ω → ℝ≥0∞)) :=
    (measurable_const : Measurable[before r n] (fun _ : Ω => (1 : ℝ≥0∞))).indicator
      ((social_meas_before r n) hB)
  have hlr := (lr_all hpos hc r n).2 _ hSb
  have conv : ∀ (μ : Measure Ω) (g : Ω → ℝ≥0∞), ∫⁻ ω, S.indicator 1 ω * g ω ∂μ =
      ∫⁻ ω in S, g ω ∂μ := by
    intro μ g
    rw [← lintegral_indicator hS]
    apply lintegral_congr; intro ω
    by_cases h : ω ∈ S <;> simp [h]
  rw [conv, conv] at hlr
  have hπ := p.measurable_planner n
  have m1 : Measurable fun ω => ENNReal.ofReal (p.plannerBelief n ω) :=
    ENNReal.measurable_ofReal.comp hπ
  have m2 : Measurable fun ω => ENNReal.ofReal (1 - p.plannerBelief n ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hπ)
  have split : ∀ μ : Measure Ω, μ S = ∫⁻ ω in S, ENNReal.ofReal (p.plannerBelief n ω) ∂μ +
      ∫⁻ ω in S, ENNReal.ofReal (1 - p.plannerBelief n ω) ∂μ := by
    intro μ
    rw [← lintegral_add_left m1, ← setLIntegral_one]
    apply setLIntegral_congr_fun hS
    intro ω _
    exact (ofReal_add_one_sub (p.planner_range n ω).1 (p.planner_range n ω).2).symm
  have prior_set : ∀ g : Ω → ℝ≥0∞, ∫⁻ ω in S, g ω ∂priorLaw m =
      2⁻¹ * (∫⁻ ω in S, g ω ∂m.highLaw + ∫⁻ ω in S, g ω ∂m.lowLaw) := by
    intro g
    rw [priorLaw, Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_add,
      lintegral_add_measure, smul_eq_mul]
  have two : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  constructor
  · rw [← p.bayes_plausible n B hB, prior_set, ← mul_assoc, two, one_mul, split, hlr, add_comm]
  · rw [← bp_compl n B hB, prior_set, ← mul_assoc, two, one_mul, split, ← hlr, add_comm]

/-- Function form: the state laws of `ν_n` have densities `2ν` and `2(1-ν)`. -/
theorem social_posterior_lintegral (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m)
    (r : Process m p τ) (n : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (p.socialBelief n ω) ∂m.highLaw =
        ∫⁻ ω, g (p.socialBelief n ω) * (2 * ENNReal.ofReal (p.socialBelief n ω)) ∂priorLaw m ∧
      ∫⁻ ω, g (p.socialBelief n ω) ∂m.lowLaw =
        ∫⁻ ω, g (p.socialBelief n ω) * (2 * ENNReal.ofReal (1 - p.socialBelief n ω))
          ∂priorLaw m := by
  have hν := p.measurable_social n
  have d1 : Measurable fun x : ℝ => 2 * ENNReal.ofReal x :=
    measurable_const.mul ENNReal.measurable_ofReal
  have d2 : Measurable fun x : ℝ => 2 * ENNReal.ofReal (1 - x) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id))
  have eh : m.highLaw.map (p.socialBelief n) =
      ((priorLaw m).map (p.socialBelief n)).withDensity (fun x => 2 * ENNReal.ofReal x) := by
    ext B hB
    rw [Measure.map_apply hν hB, withDensity_apply _ hB, setLIntegral_map hB d1 hν,
      lintegral_const_mul (f := fun ω => ENNReal.ofReal (p.socialBelief n ω)) _
        (ENNReal.measurable_ofReal.comp hν)]
    exact (social_posterior hpos hc r n B hB).1
  have el : m.lowLaw.map (p.socialBelief n) =
      ((priorLaw m).map (p.socialBelief n)).withDensity (fun x => 2 * ENNReal.ofReal (1 - x)) := by
    ext B hB
    rw [Measure.map_apply hν hB, withDensity_apply _ hB, setLIntegral_map hB d2 hν,
      lintegral_const_mul (f := fun ω => ENNReal.ofReal (1 - p.socialBelief n ω)) _
        (ENNReal.measurable_ofReal.comp (measurable_const.sub hν))]
    exact (social_posterior hpos hc r n B hB).2
  constructor
  · rw [← lintegral_map hg hν, eh, lintegral_withDensity_eq_lintegral_mul _ d1 hg,
      lintegral_map (d1.mul hg) hν]
    exact lintegral_congr fun ω => mul_comm _ _
  · rw [← lintegral_map hg hν, el, lintegral_withDensity_eq_lintegral_mul _ d2 hg,
      lintegral_map (d2.mul hg) hν]
    exact lintegral_congr fun ω => mul_comm _ _

/-- The prior integral of a function of `ν_n`, weighted by the two state laws. -/
theorem prior_split_social (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ)
    (n : ℕ) (gh gl : ℝ → ℝ≥0∞) (hgh : Measurable gh) (hgl : Measurable gl) :
    2⁻¹ * (∫⁻ ω, gh (p.socialBelief n ω) ∂m.highLaw + ∫⁻ ω, gl (p.socialBelief n ω) ∂m.lowLaw) =
      ∫⁻ ω, (gh (p.socialBelief n ω) * ENNReal.ofReal (p.socialBelief n ω) +
        gl (p.socialBelief n ω) * ENNReal.ofReal (1 - p.socialBelief n ω)) ∂priorLaw m := by
  rw [(social_posterior_lintegral hpos hc r n gh hgh).1,
    (social_posterior_lintegral hpos hc r n gl hgl).2]
  have hν := p.measurable_social n
  have a1 : Measurable fun ω => gh (p.socialBelief n ω) * ENNReal.ofReal (p.socialBelief n ω) :=
    (hgh.comp hν).mul (ENNReal.measurable_ofReal.comp hν)
  have a2 : Measurable fun ω => gl (p.socialBelief n ω) * ENNReal.ofReal (1 - p.socialBelief n ω) :=
    (hgl.comp hν).mul (ENNReal.measurable_ofReal.comp (measurable_const.sub hν))
  have r1 : ∫⁻ ω, gh (p.socialBelief n ω) * (2 * ENNReal.ofReal (p.socialBelief n ω)) ∂priorLaw m
      = 2 * ∫⁻ ω, gh (p.socialBelief n ω) * ENNReal.ofReal (p.socialBelief n ω) ∂priorLaw m := by
    rw [← lintegral_const_mul _ a1]; congr 1; funext ω; ring
  have r2 : ∫⁻ ω, gl (p.socialBelief n ω) * (2 * ENNReal.ofReal (1 - p.socialBelief n ω))
      ∂priorLaw m = 2 * ∫⁻ ω, gl (p.socialBelief n ω) * ENNReal.ofReal (1 - p.socialBelief n ω)
      ∂priorLaw m := by
    rw [← lintegral_const_mul _ a2]; congr 1; funext ω; ring
  rw [r1, r2, lintegral_add_left a1, ← mul_add, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The pre-signal mistake probability dominates `E[min(ν, 1-ν)]`. -/
theorem preSignal_ge_min (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (min (p.socialBelief n ω) (1 - p.socialBelief n ω)) ∂priorLaw m ≤
      preSignalMistakeProbability m p τ n := by
  let Bt : Set ℝ := {x | privateBeliefCutoff x (τ.offer n x) ≤ 1 / 2}
  have hBt : MeasurableSet Bt :=
    measurableSet_le (cutoff_meas' τ n measurable_id) measurable_const
  have eT : {ω | preSignalAction p τ n ω = true} = p.socialBelief n ⁻¹' Bt := by
    ext ω; simp [preSignalAction, realizedCutoff, Bt]
  have eF : {ω | preSignalAction p τ n ω = false} = p.socialBelief n ⁻¹' Btᶜ := by
    ext ω; simp [preSignalAction, realizedCutoff, Bt]
  unfold preSignalMistakeProbability
  rw [eT, eF, (social_posterior hpos hc r n _ hBt.compl).1, (social_posterior hpos hc r n _ hBt).2]
  rw [← mul_add, mul_div_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hν := p.measurable_social n
  rw [← lintegral_indicator (hν hBt.compl), ← lintegral_indicator (hν hBt),
    ← lintegral_add_left (Measurable.indicator (f := fun ω => ENNReal.ofReal (p.socialBelief n ω))
      (ENNReal.measurable_ofReal.comp hν) (hν hBt.compl))]
  apply lintegral_mono; intro ω
  simp only
  by_cases h : p.socialBelief n ω ∈ Bt
  · have h' : ω ∉ p.socialBelief n ⁻¹' Btᶜ := by simpa using h
    have h'' : ω ∈ p.socialBelief n ⁻¹' Bt := h
    rw [Set.indicator_of_notMem h', Set.indicator_of_mem h'', zero_add]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  · have h' : ω ∈ p.socialBelief n ⁻¹' Btᶜ := by simpa using h
    have h'' : ω ∉ p.socialBelief n ⁻¹' Bt := h
    rw [Set.indicator_of_mem h', Set.indicator_of_notMem h'', add_zero]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The Theorem 2 construction -/

lemma expit_pos (x : ℝ) : 0 < expit x := by unfold expit; positivity

lemma expit_lt_one (x : ℝ) : expit x < 1 := by
  unfold expit; rw [div_lt_one (by positivity)]; linarith

lemma logOdds_expit (x : ℝ) : logOdds (expit x) = x := by
  unfold logOdds expit
  have h : (1 + Real.exp x) ≠ 0 := by positivity
  have : Real.exp x / (1 + Real.exp x) / (1 - Real.exp x / (1 + Real.exp x)) = Real.exp x := by
    field_simp; ring
  rw [this, Real.log_exp]

lemma clampedCutoff_mem {β η : ℝ} (n : ℕ) (hc1 : cutoffFloor β η n < 1) {π : ℝ}
    (h0 : 0 < π) (h1 : π < 1) :
    0 < clampedCutoff β η n π ∧ clampedCutoff β η n π < 1 := by
  unfold clampedCutoff
  split_ifs with h
  · exact ⟨lt_max_of_lt_right (by linarith), max_lt hc1 (by linarith)⟩
  · exact ⟨lt_min (by linarith) (by linarith), min_lt_of_right_lt (by linarith)⟩

lemma offer_formula_abs {μ π : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (h0 : 0 < π) (h1 : π < 1) :
    |(1 - μ - π) / ((1 - μ) * (1 - π) + μ * π)| < 1 := by
  have a := mul_pos (sub_pos.2 hμ1) (sub_pos.2 h1)
  have b := mul_pos hμ0 h0
  have hD : 0 < (1 - μ) * (1 - π) + μ * π := by linarith
  rw [abs_div, abs_of_pos hD, div_lt_one hD, abs_lt]
  constructor <;> nlinarith

lemma cutoff_of_offer {μ π : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (h0 : 0 < π) (h1 : π < 1) :
    privateBeliefCutoff π ((1 - μ - π) / ((1 - μ) * (1 - π) + μ * π)) = μ := by
  have a := mul_pos (sub_pos.2 hμ1) (sub_pos.2 h1)
  have b := mul_pos hμ0 h0
  set D := (1 - μ) * (1 - π) + μ * π with hDdef
  have hD : 0 < D := by linarith
  have e1 : 1 - (1 - μ - π) / D = 2 * (μ * π) / D := by
    field_simp; rw [hDdef]; ring
  have e2 : 1 + (1 - μ - π) / D = 2 * ((1 - μ) * (1 - π)) / D := by
    field_simp; rw [hDdef]; ring
  unfold privateBeliefCutoff
  rw [e1, e2]
  have h1π : 0 < 1 - π := by linarith
  have hden : 0 < π * (2 * ((1 - μ) * (1 - π)) / D) + (1 - π) * (2 * (μ * π) / D) := by
    positivity
  rw [div_eq_iff hden.ne']
  field_simp
  ring

lemma constructedOffer_eq (β η : ℝ) (n : ℕ) (π : ℝ) :
    constructedOffer β η n π = (1 - clampedCutoff β η n π - π) /
      ((1 - clampedCutoff β η n π) * (1 - π) + clampedCutoff β η n π * π) := rfl

lemma measurable_clampedCutoff (β η : ℝ) (n : ℕ) : Measurable (clampedCutoff β η n) := by
  unfold clampedCutoff
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (measurable_const.max (measurable_const.sub measurable_id))
    (measurable_const.min (measurable_const.sub measurable_id))

lemma measurable_constructedOffer (β η : ℝ) (n : ℕ) : Measurable (constructedOffer β η n) := by
  have h := measurable_clampedCutoff β η n
  have : constructedOffer β η n = fun π => (1 - clampedCutoff β η n π - π) /
      ((1 - clampedCutoff β η n π) * (1 - π) + clampedCutoff β η n π * π) := rfl
  rw [this]
  fun_prop

/-- The transfer scheme of Theorem 2. -/
def schemeC (β η : ℝ) (hc : ∀ n, cutoffFloor β η n < 1) : TransferScheme where
  offer := constructedOffer β η
  measurable_offer := measurable_constructedOffer β η
  interior_lt_one n ν h0 h1 := by
    obtain ⟨a, b⟩ := clampedCutoff_mem n (hc n) h0 h1
    rw [constructedOffer_eq]
    exact offer_formula_abs a b h0 h1

/-- The cutoff implemented by the constructed offer at public belief `ν`. -/
def cutC (β η : ℝ) (n : ℕ) (ν : ℝ) : ℝ := privateBeliefCutoff ν (constructedOffer β η n ν)

lemma cutC_eq {β η : ℝ} {n : ℕ} (hc1 : cutoffFloor β η n < 1) {ν : ℝ} (h0 : 0 < ν)
    (h1 : ν < 1) : cutC β η n ν = clampedCutoff β η n ν := by
  obtain ⟨a, b⟩ := clampedCutoff_mem n hc1 h0 h1
  unfold cutC; rw [constructedOffer_eq]; exact cutoff_of_offer a b h0 h1

lemma measurable_cutC (β η : ℝ) (n : ℕ) : Measurable (cutC β η n) := by
  have h := measurable_constructedOffer β η n
  unfold cutC privateBeliefCutoff
  fun_prop

/-- Planner log odds along the constructed process. -/
def LC (m : Model Ω) (β η : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun ω => LC m β η n ω +
      update m (decide (m.privateBelief n ω ≥ cutC β η n (expit (LC m β η n ω))))
        (cutC β η n (expit (LC m β η n ω)))

/-- The constructed actions. -/
def actC (m : Model Ω) (β η : ℝ) (n : ℕ) (ω : Ω) : Bool :=
  decide (m.privateBelief n ω ≥ cutC β η n (expit (LC m β η n ω)))

lemma LC_succ (m : Model Ω) (β η : ℝ) (n : ℕ) (ω : Ω) :
    LC m β η (n + 1) ω = LC m β η n ω +
      update m (actC m β η n ω) (cutC β η n (expit (LC m β η n ω))) := rfl

lemma meas_decide {𝓜 : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Measurable[𝓜] f)
    (hg : Measurable[𝓜] g) : Measurable[𝓜] (fun ω => decide (f ω ≥ g ω)) := by
  apply measurable_to_countable'
  intro b
  cases b
  · have : (fun ω => decide (f ω ≥ g ω)) ⁻¹' {false} = {ω | f ω < g ω} := by ext ω; simp
    rw [this]; exact measurableSet_lt hf hg
  · have : (fun ω => decide (f ω ≥ g ω)) ⁻¹' {true} = {ω | g ω ≤ f ω} := by ext ω; simp
    rw [this]; exact measurableSet_le hg hf

lemma meas_step {𝓜 : MeasurableSpace Ω} (F : Bool → ℝ → ℝ) (hF : ∀ b, Measurable (F b))
    {L : Ω → ℝ} {b : Ω → Bool}
    (hL : Measurable[𝓜] L) (hb : Measurable[𝓜] b) (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable[𝓜] (fun ω => L ω + F (b ω) (g (L ω))) := by
  have : (fun ω => F (b ω) (g (L ω))) = fun ω =>
      if b ω = true then F true (g (L ω)) else F false (g (L ω)) := by
    funext ω; cases b ω <;> rfl
  have h2 : Measurable[𝓜] (fun ω => F (b ω) (g (L ω))) := by
    rw [this]
    exact Measurable.ite (hb (measurableSet_singleton true))
      ((hF true).comp (hg.comp hL)) ((hF false).comp (hg.comp hL))
  exact hL.add h2

lemma LC_succ_fun (m : Model Ω) (β η : ℝ) (n : ℕ) :
    LC m β η (n + 1) = fun ω => LC m β η n ω + update m (actC m β η n ω)
      ((fun x => cutC β η n (expit x)) (LC m β η n ω)) := funext (LC_succ m β η n)

lemma measurable_q (m : Model Ω) (n : ℕ) : Measurable (m.privateBelief n) := m.iid_high.1 n

lemma meas_LC_gen {𝓜 : ℕ → MeasurableSpace Ω} (m : Model Ω) (β η : ℝ)
    (hmono : ∀ n, 𝓜 n ≤ 𝓜 (n + 1)) (hq : ∀ n, Measurable[𝓜 (n + 1)] (m.privateBelief n) ∨
      Measurable[𝓜 (n + 1)] (actC m β η n)) :
    ∀ n, Measurable[𝓜 n] (LC m β η n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hL : Measurable[𝓜 (n + 1)] (LC m β η n) := ih.mono (hmono n) le_rfl
    have hg : Measurable (fun x => cutC β η n (expit x)) :=
      (measurable_cutC β η n).comp measurable_expit
    have hb : Measurable[𝓜 (n + 1)] (actC m β η n) := by
      rcases hq n with h | h
      · exact meas_decide h (hg.comp hL)
      · exact h
    rw [LC_succ_fun]
    exact meas_step (update m) (measurable_update m) hL hb (fun x => cutC β η n (expit x)) hg

lemma measurable_LC (m : Model Ω) (β η : ℝ) (n : ℕ) : Measurable (LC m β η n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hg : Measurable (fun x => cutC β η n (expit x)) :=
      (measurable_cutC β η n).comp measurable_expit
    have hb : Measurable (actC m β η n) := meas_decide (measurable_q m n) (hg.comp ih)
    rw [LC_succ_fun]
    exact meas_step (update m) (measurable_update m) ih hb (fun x => cutC β η n (expit x)) hg

/-- The full-disclosure policy of Theorem 2. -/
def policyC (m : Model Ω) (β η : ℝ) : DisclosurePolicy m where
  plannerBelief n ω := expit (LC m β η n ω)
  socialBelief n ω := expit (LC m β η n ω)
  measurable_planner n := measurable_expit.comp (measurable_LC m β η n)
  measurable_social n := measurable_expit.comp (measurable_LC m β η n)
  planner_range n ω := ⟨(expit_pos _).le, (expit_lt_one _).le⟩
  social_range n ω := ⟨(expit_pos _).le, (expit_lt_one _).le⟩
  bayes_plausible n A hA := rfl

lemma hist_mono_C (m : Model Ω) (β η : ℝ) {k n : ℕ} (h : k ≤ n) :
    plannerHistory (policyC m β η) (actC m β η) k ≤
      plannerHistory (policyC m β η) (actC m β η) n := by
  unfold plannerHistory
  exact biSup_mono fun i hi => by simp only [Finset.mem_range] at *; omega

lemma meas_LC_hist (m : Model Ω) (β η : ℝ) (n : ℕ) :
    Measurable[plannerHistory (policyC m β η) (actC m β η) n] (LC m β η n) := by
  refine meas_LC_gen m β η (fun n => hist_mono_C m β η (Nat.le_succ n)) (fun n => Or.inr ?_) n
  apply Measurable.of_comap_le
  unfold plannerHistory
  exact le_iSup₂_of_le (f := fun k (_ : k ∈ Finset.range (n + 1)) =>
    MeasurableSpace.comap (actC m β η k) inferInstance ⊔
      MeasurableSpace.comap ((policyC m β η).socialBelief k) inferInstance) n (by simp)
    le_sup_left

lemma garblingC (m : Model Ω) (β η : ℝ) (n : ℕ) :
    IsGarbling (policyC m β η) (actC m β η) n := by
  refine ⟨fun ω => Measure.dirac (expit (LC m β η n ω)), fun ω => inferInstance, ?_, ?_⟩
  · exact Measure.measurable_dirac.comp (measurable_expit.comp (meas_LC_hist m β η n))
  · intro A _ B hB
    have hS : MeasurableSet ((policyC m β η).socialBelief n ⁻¹' B) :=
      (policyC m β η).measurable_social n hB
    have key : ∀ μ : Measure Ω, μ (A ∩ (policyC m β η).socialBelief n ⁻¹' B) =
        ∫⁻ ω in A, Measure.dirac (expit (LC m β η n ω)) B ∂μ := by
      intro μ
      have : ∀ ω, Measure.dirac (expit (LC m β η n ω)) B =
          ((policyC m β η).socialBelief n ⁻¹' B).indicator 1 ω := by
        intro ω; rw [Measure.dirac_apply' _ hB]; rfl
      simp_rw [this]
      rw [lintegral_indicator_one hS, Measure.restrict_apply hS, Set.inter_comm]
    exact ⟨key _, key _⟩

set_option warn.classDefReducibility false in
/-- The σ-algebra of the first `n` private beliefs. -/
def Qσ (m : Model Ω) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ k ∈ Finset.range n, MeasurableSpace.comap (m.privateBelief k) inferInstance

lemma Qσ_mono (m : Model Ω) {k n : ℕ} (h : k ≤ n) : Qσ m k ≤ Qσ m n := by
  unfold Qσ
  exact biSup_mono fun i hi => by simp only [Finset.mem_range] at *; omega

lemma q_meas_Qσ (m : Model Ω) (n : ℕ) : Measurable[Qσ m (n + 1)] (m.privateBelief n) := by
  apply Measurable.of_comap_le
  unfold Qσ
  exact le_iSup₂_of_le (f := fun k (_ : k ∈ Finset.range (n + 1)) =>
    MeasurableSpace.comap (m.privateBelief k) inferInstance) n (by simp) le_rfl

lemma LC_meas_Qσ (m : Model Ω) (β η : ℝ) (n : ℕ) : Measurable[Qσ m n] (LC m β η n) :=
  meas_LC_gen m β η (fun n => Qσ_mono m (Nat.le_succ n)) (fun n => Or.inl (q_meas_Qσ m n)) n

lemma act_meas_Qσ (m : Model Ω) (β η : ℝ) (n : ℕ) : Measurable[Qσ m (n + 1)] (actC m β η n) :=
  meas_decide (q_meas_Qσ m n) (((measurable_cutC β η n).comp measurable_expit).comp
    ((LC_meas_Qσ m β η n).mono (Qσ_mono m (Nat.le_succ n)) le_rfl))

lemma before_le_Qσ (m : Model Ω) (β η : ℝ) (n : ℕ) :
    plannerHistory (policyC m β η) (actC m β η) n ⊔
      MeasurableSpace.comap ((policyC m β η).socialBelief n) inferInstance ≤ Qσ m n := by
  have hν : ∀ k, Measurable[Qσ m k] ((policyC m β η).socialBelief k) :=
    fun k => measurable_expit.comp (LC_meas_Qσ m β η k)
  refine sup_le ?_ (hν n).comap_le
  unfold plannerHistory
  refine iSup₂_le fun k hk => sup_le ?_ ?_
  · have hk' : k + 1 ≤ n := by simp only [Finset.mem_range] at hk; omega
    exact (act_meas_Qσ m β η k).comap_le.trans (Qσ_mono m hk')
  · have hk' : k ≤ n := by simp only [Finset.mem_range] at hk; omega
    exact (hν k).comap_le.trans (Qσ_mono m hk')

lemma indepC (m : Model Ω) (β η : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hiid : ConditionallyIID μ m.privateBelief) (n : ℕ) :
    Indep (MeasurableSpace.comap (m.privateBelief n) inferInstance)
      (plannerHistory (policyC m β η) (actC m β η) n ⊔
        MeasurableSpace.comap ((policyC m β η).socialBelief n) inferInstance) μ := by
  have hI : iIndepFun m.privateBelief μ :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.2 (fun S _ hs => hiid.2.2 S _ hs)
  have hI' := (iIndepFun_iff_iIndep _ _ _).1 hI
  have h := indep_iSup_of_disjoint (fun i => (hiid.1 i).comap_le) hI'
    (S := {n}) (T := ↑(Finset.range n)) (by simp)
  have e1 : (⨆ i ∈ ({n} : Set ℕ), MeasurableSpace.comap (m.privateBelief i) inferInstance) =
      MeasurableSpace.comap (m.privateBelief n) inferInstance := by simp
  have e2 : (⨆ i ∈ (↑(Finset.range n) : Set ℕ),
      MeasurableSpace.comap (m.privateBelief i) inferInstance) = Qσ m n := by
    simp [Qσ]
  rw [e1, e2] at h
  exact indep_of_indep_of_le_right h (before_le_Qσ m β η n)

/-- The process of Theorem 2. -/
def processC (m : Model Ω) (β η : ℝ) (hc : ∀ n, cutoffFloor β η n < 1) :
    Process m (policyC m β η) (schemeC β η hc) where
  action := actC m β η
  measurable_action n := meas_decide (measurable_q m n)
    (((measurable_cutC β η n).comp measurable_expit).comp (measurable_LC m β η n))
  planner_initial ω := by
    show expit 0 = 1 / 2
    unfold expit; norm_num
  planner_interior n ω := ⟨expit_pos _, expit_lt_one _⟩
  social_interior n ω := ⟨expit_pos _, expit_lt_one _⟩
  disclosure_garbling n := garblingC m β η n
  private_independent_high n := indepC m β η m.highLaw m.iid_high n
  private_independent_low n := indepC m β η m.lowLaw m.iid_low n
  rational_action n ω := rfl
  planner_update n ω := by
    show logOdds (expit (LC m β η (n + 1) ω)) = logOdds (expit (LC m β η n ω)) + _
    rw [logOdds_expit, logOdds_expit, LC_succ]
    rfl

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Pointwise facts on the clamped cutoff and the constructed offer -/

section clamp
variable {β η : ℝ} {n : ℕ} {ν : ℝ}

lemma clamp_bounds (hc1 : cutoffFloor β η n < 1 / 2) (h0 : 0 < ν) (h1 : ν < 1) :
    cutoffFloor β η n ≤ clampedCutoff β η n ν ∧
      clampedCutoff β η n ν ≤ 1 - cutoffFloor β η n := by
  unfold clampedCutoff
  split_ifs with h
  · exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
  · exact ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩

lemma clamp_high (hc1 : cutoffFloor β η n < 1 / 2) (h : 1 - cutoffFloor β η n ≤ ν) :
    clampedCutoff β η n ν = cutoffFloor β η n := by
  unfold clampedCutoff
  rw [if_pos (by linarith)]; exact max_eq_left (by linarith)

lemma clamp_low (hc1 : cutoffFloor β η n < 1 / 2) (h : ν ≤ cutoffFloor β η n) :
    clampedCutoff β η n ν = 1 - cutoffFloor β η n := by
  unfold clampedCutoff
  rw [if_neg (by linarith)]; exact min_eq_left (by linarith)

lemma clamp_mid (h1 : cutoffFloor β η n ≤ ν) (h2 : ν ≤ 1 - cutoffFloor β η n) :
    clampedCutoff β η n ν = 1 - ν := by
  unfold clampedCutoff
  split_ifs with h
  · exact max_eq_right (by linarith)
  · exact min_eq_right (by linarith)

lemma offer_den_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (h0 : 0 < ν) (h1 : ν < 1) :
    0 < (1 - μ) * (1 - ν) + μ * ν := by
  have a := mul_pos (sub_pos.2 hμ1) (sub_pos.2 h1)
  have b := mul_pos hμ0 h0
  linarith

lemma offer_mid (h1 : cutoffFloor β η n ≤ ν) (h2 : ν ≤ 1 - cutoffFloor β η n) :
    constructedOffer β η n ν = 0 := by
  rw [constructedOffer_eq, clamp_mid h1 h2, show 1 - (1 - ν) - ν = 0 by ring, zero_div]

lemma offer_high (hc0 : 0 < cutoffFloor β η n) (hc1 : cutoffFloor β η n < 1 / 2)
    (h : 1 - cutoffFloor β η n < ν) (h1 : ν < 1) : constructedOffer β η n ν < 0 := by
  rw [constructedOffer_eq, clamp_high hc1 h.le]
  exact div_neg_of_neg_of_pos (by linarith) (offer_den_pos hc0 (by linarith) (by linarith) h1)

lemma offer_low (hc1 : cutoffFloor β η n < 1 / 2) (h : ν < cutoffFloor β η n) (h0 : 0 < ν) :
    0 < constructedOffer β η n ν := by
  rw [constructedOffer_eq, clamp_low hc1 h.le]
  exact div_pos (by linarith) (offer_den_pos (by linarith) (by linarith) h0 (by linarith))

lemma offer_abs_lt (hc1 : cutoffFloor β η n < 1) (h0 : 0 < ν) (h1 : ν < 1) :
    |constructedOffer β η n ν| < 1 := by
  obtain ⟨a, b⟩ := clampedCutoff_mem n hc1 h0 h1
  rw [constructedOffer_eq]; exact offer_formula_abs a b h0 h1

lemma offer_big (hc0 : 0 < cutoffFloor β η n) (hc1 : cutoffFloor β η n < 1 / 2)
    (h : 1 - cutoffFloor β η n / 3 ≤ ν) (h1 : ν < 1) :
    1 / 2 ≤ |constructedOffer β η n ν| := by
  set c := cutoffFloor β η n
  rw [constructedOffer_eq, clamp_high hc1 (by linarith)]
  have hD := offer_den_pos hc0 (by linarith) (by linarith) h1
  rw [abs_div, abs_of_neg (by linarith), abs_of_pos hD, le_div_iff₀ hD]
  nlinarith

end clamp

/-! ### Payments -/

/-- The payment made for offer `x` and action `b`. -/
def pay (x : ℝ) (b : Bool) : ℝ :=
  if (0 < x ∧ b = true) ∨ (x < 0 ∧ b = false) then |x| else 0

lemma pay_nonneg (x : ℝ) (b : Bool) : 0 ≤ pay x b := by
  unfold pay; split_ifs <;> simp

lemma pay_le_abs (x : ℝ) (b : Bool) : pay x b ≤ |x| := by
  unfold pay; split_ifs <;> simp

lemma pay_zero (b : Bool) : pay 0 b = 0 := by simp [pay]

lemma pay_neg_true {x : ℝ} (h : x < 0) : pay x true = 0 := by
  unfold pay; rw [if_neg]; rintro (⟨h', -⟩ | ⟨-, h'⟩) <;> [linarith; simp at h']

lemma pay_pos_false {x : ℝ} (h : 0 < x) : pay x false = 0 := by
  unfold pay; rw [if_neg]; rintro (⟨-, h'⟩ | ⟨h', -⟩) <;> [simp at h'; linarith]

lemma measurable_pay {f : ℝ → ℝ} (hf : Measurable f) (b : Bool) :
    Measurable (fun y => pay (f y) b) := by
  unfold pay
  refine Measurable.ite ?_ (continuous_abs.measurable.comp hf) measurable_const
  cases b
  · simpa using measurableSet_lt hf measurable_const
  · simpa using measurableSet_lt measurable_const hf

/-! ### The pointwise expenditure bound -/

lemma symm_high {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} (hsymm : SymmetricPrivateBeliefs m)
    {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : 1 - lowCDF m (1 - c) = highCDF m c := by
  have := hsymm c ⟨h0, h1⟩; linarith

lemma symm_low {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} (hsymm : SymmetricPrivateBeliefs m)
    {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : 1 - highCDF m (1 - c) = lowCDF m c := by
  have := hsymm (1 - c) ⟨by linarith, by linarith⟩
  rw [sub_sub_cancel] at this; linarith

lemma highCDF_mem (m : Model Ω) (x : ℝ) : 0 ≤ highCDF m x ∧ highCDF m x ≤ 1 :=
  ⟨cdf_nonneg m true x, cdf_le_one m true x⟩

lemma lowCDF_mem (m : Model Ω) (x : ℝ) : 0 ≤ lowCDF m x ∧ lowCDF m x ≤ 1 :=
  ⟨cdf_nonneg m false x, cdf_le_one m false x⟩

lemma H_bound {m : Model Ω} (hsymm : SymmetricPrivateBeliefs m) {β η : ℝ} {n : ℕ} {ν : ℝ}
    (hc0 : 0 < cutoffFloor β η n) (hc1 : cutoffFloor β η n < 1 / 2) (h0 : 0 < ν) (h1 : ν < 1) :
    ((1 - highCDF m (clampedCutoff β η n ν)) * pay (constructedOffer β η n ν) true +
        highCDF m (clampedCutoff β η n ν) * pay (constructedOffer β η n ν) false) * ν +
      ((1 - lowCDF m (clampedCutoff β η n ν)) * pay (constructedOffer β η n ν) true +
        lowCDF m (clampedCutoff β η n ν) * pay (constructedOffer β η n ν) false) * (1 - ν) ≤
      highCDF m (cutoffFloor β η n) + cutoffFloor β η n * lowCDF m (cutoffFloor β η n) := by
  set c := cutoffFloor β η n
  obtain ⟨a0, a1⟩ := highCDF_mem m c
  obtain ⟨b0, b1⟩ := lowCDF_mem m c
  have hx1 := offer_abs_lt (by linarith : c < 1) h0 h1
  by_cases hH : 1 - c < ν
  · rw [clamp_high hc1 hH.le, pay_neg_true (offer_high hc0 hc1 hH h1)]
    have p0 := pay_nonneg (constructedOffer β η n ν) false
    have p1 := (pay_le_abs (constructedOffer β η n ν) false).trans hx1.le
    set q := pay (constructedOffer β η n ν) false
    have e1 : 0 ≤ highCDF m c * (1 - q * ν) := mul_nonneg a0 (by nlinarith)
    have e2 : 0 ≤ lowCDF m c * (c - q * (1 - ν)) := mul_nonneg b0 (by nlinarith)
    nlinarith
  by_cases hL : ν < c
  · rw [clamp_low hc1 hL.le, pay_pos_false (offer_low hc1 hL h0),
      symm_low hsymm hc0.le (by linarith), symm_high hsymm hc0.le (by linarith)]
    have p0 := pay_nonneg (constructedOffer β η n ν) true
    have p1 := (pay_le_abs (constructedOffer β η n ν) true).trans hx1.le
    set q := pay (constructedOffer β η n ν) true
    have e1 : 0 ≤ lowCDF m c * (c - q * ν) := mul_nonneg b0 (by nlinarith)
    have e2 : 0 ≤ highCDF m c * (1 - q * (1 - ν)) := mul_nonneg a0 (by nlinarith)
    nlinarith
  · rw [offer_mid (not_lt.1 hL) (by linarith), pay_zero, pay_zero]
    nlinarith

/-! ### Per-time estimates for the constructed process -/

lemma combo_eq {a x y w : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) :
    (ENNReal.ofReal (1 - a) * ENNReal.ofReal x + ENNReal.ofReal a * ENNReal.ofReal y) *
      ENNReal.ofReal w = ENNReal.ofReal (((1 - a) * x + a * y) * w) := by
  have h1 : 0 ≤ 1 - a := by linarith
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul ha0,
    ← ENNReal.ofReal_add (mul_nonneg h1 hx) (mul_nonneg ha0 hy),
    ← ENNReal.ofReal_mul (add_nonneg (mul_nonneg h1 hx) (mul_nonneg ha0 hy))]

section process
variable {m : Model Ω} {β η : ℝ} (hc : ∀ n, cutoffFloor β η n < 1)

lemma social_C (n : ℕ) (ω : Ω) :
    (policyC m β η).socialBelief n ω = expit (LC m β η n ω) := rfl

lemma exp_step (hcont : ContinuousPrivateCDFs m) (hpos : CDFPos m)
    (hsymm : SymmetricPrivateBeliefs m) (n : ℕ) (hc0 : 0 < cutoffFloor β η n)
    (hc12 : cutoffFloor β η n < 1 / 2) :
    ∫⁻ ω, ENNReal.ofReal (paidTransfer (processC m β η hc) n ω) ∂priorLaw m ≤
      ENNReal.ofReal (highCDF m (cutoffFloor β η n) +
        cutoffFloor β η n * lowCDF m (cutoffFloor β η n)) := by
  set r := processC m β η hc
  set ν := (policyC m β η).socialBelief n
  let g : Bool → ℝ → ℝ≥0∞ := fun b y => ENNReal.ofReal (pay (constructedOffer β η n y) b)
  have hg : ∀ b, Measurable (g b) := fun b =>
    (measurable_pay (measurable_constructedOffer β η n) b).ennreal_ofReal
  let G : Bool → ℝ → ℝ≥0∞ := fun θ y =>
    ENNReal.ofReal (1 - cdf m θ (cutC β η n y)) * g true y +
      ENNReal.ofReal (cdf m θ (cutC β η n y)) * g false y
  have hG : ∀ θ, Measurable (G θ) := fun θ =>
    ((measurable_const.sub ((cdf_measurable m θ).comp (measurable_cutC β η n))).ennreal_ofReal.mul
      (hg true)).add
      (((cdf_measurable m θ).comp (measurable_cutC β η n)).ennreal_ofReal.mul (hg false))
  have hstep : ∀ θ, ∫⁻ ω, ENNReal.ofReal (paidTransfer r n ω) ∂law m θ =
      ∫⁻ ω, G θ (ν ω) ∂law m θ := fun θ =>
    lintegral_action hcont r θ n ν (social_meas_before r n) g hg
  have h1 := hstep true
  have h2 := hstep false
  change ∫⁻ ω, _ ∂m.highLaw = ∫⁻ ω, _ ∂m.highLaw at h1
  change ∫⁻ ω, _ ∂m.lowLaw = ∫⁻ ω, _ ∂m.lowLaw at h2
  rw [lintegral_prior, h1, h2, prior_split_social hpos hcont r n _ _ (hG true) (hG false)]
  calc ∫⁻ ω, (G true (ν ω) * ENNReal.ofReal (ν ω) + G false (ν ω) * ENNReal.ofReal (1 - ν ω))
        ∂priorLaw m ≤ ∫⁻ _, ENNReal.ofReal (highCDF m (cutoffFloor β η n) +
          cutoffFloor β η n * lowCDF m (cutoffFloor β η n)) ∂priorLaw m := by
        apply lintegral_mono; intro ω
        have h0 : 0 < ν ω := expit_pos _
        have h1 : ν ω < 1 := expit_lt_one _
        simp only [G, g, cdf, ↓reduceIte, Bool.false_eq_true]
        rw [cutC_eq (hc n) h0 h1]
        obtain ⟨a0, a1⟩ := highCDF_mem m (clampedCutoff β η n (ν ω))
        obtain ⟨b0, b1⟩ := lowCDF_mem m (clampedCutoff β η n (ν ω))
        rw [combo_eq a0 a1 (pay_nonneg _ _) (pay_nonneg _ _) h0.le,
          combo_eq b0 b1 (pay_nonneg _ _) (pay_nonneg _ _) (by linarith),
          ← ENNReal.ofReal_add (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (pay_nonneg _ _))
            (mul_nonneg a0 (pay_nonneg _ _))) h0.le)
            (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (pay_nonneg _ _))
            (mul_nonneg b0 (pay_nonneg _ _))) (by linarith))]
        exact ENNReal.ofReal_le_ofReal (H_bound hsymm hc0 hc12 h0 h1)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

lemma mist_high (hcont : ContinuousPrivateCDFs m) (n : ℕ)
    (hc12 : cutoffFloor β η n < 1 / 2) :
    m.highLaw {ω | (processC m β η hc).action n ω = false} ≤
      ENNReal.ofReal (highCDF m (cutoffFloor β η n)) +
        m.highLaw {ω | (policyC m β η).plannerBelief n ω < 1 - cutoffFloor β η n} := by
  set r := processC m β η hc
  set ν := (policyC m β η).socialBelief n
  let g : Bool → ℝ → ℝ≥0∞ := fun b _ => if b then 0 else 1
  have hS : MeasurableSet {ω | r.action n ω = false} :=
    r.measurable_action n (measurableSet_singleton false)
  have hT : MeasurableSet {ω | (policyC m β η).plannerBelief n ω < 1 - cutoffFloor β η n} :=
    measurableSet_lt ((policyC m β η).measurable_planner n) measurable_const
  have e : m.highLaw {ω | r.action n ω = false} = ∫⁻ ω, g (r.action n ω) (ν ω) ∂law m true := by
    rw [← lintegral_indicator_one hS]
    change _ = ∫⁻ ω, _ ∂m.highLaw
    congr 1; funext ω
    simp only [g, Set.indicator, Set.mem_setOf_eq]
    cases r.action n ω <;> simp
  rw [e, lintegral_action hcont r true n ν (social_meas_before r n) g (fun b => measurable_const)]
  change ∫⁻ ω, _ ∂m.highLaw ≤ _
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (highCDF m (cutoffFloor β η n)) +
        {ω | (policyC m β η).plannerBelief n ω < 1 - cutoffFloor β η n}.indicator 1 ω)
          ∂m.highLaw := by
        apply lintegral_mono; intro ω
        simp only [g, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add, mul_one]
        by_cases hν : ν ω < 1 - cutoffFloor β η n
        · rw [Set.indicator_of_mem (show ω ∈ {ω | (policyC m β η).plannerBelief n ω <
            1 - cutoffFloor β η n} from hν), Pi.one_apply]
          exact (ENNReal.ofReal_le_one.2 (cdf_le_one m true _)).trans le_add_self
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | (policyC m β η).plannerBelief n ω <
            1 - cutoffFloor β η n} from hν), add_zero]
          change ENNReal.ofReal (highCDF m (cutC β η n (ν ω))) ≤ _
          have h0 : 0 < ν ω := expit_pos _
          have h1 : ν ω < 1 := expit_lt_one _
          rw [cutC_eq (hc n) h0 h1, clamp_high hc12 (not_lt.1 hν)]
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hT]

lemma mist_low (hcont : ContinuousPrivateCDFs m) (hsymm : SymmetricPrivateBeliefs m) (n : ℕ)
    (hc0 : 0 < cutoffFloor β η n) (hc12 : cutoffFloor β η n < 1 / 2) :
    m.lowLaw {ω | (processC m β η hc).action n ω = true} ≤
      ENNReal.ofReal (highCDF m (cutoffFloor β η n)) +
        m.lowLaw {ω | (policyC m β η).plannerBelief n ω > cutoffFloor β η n} := by
  set r := processC m β η hc
  set ν := (policyC m β η).socialBelief n
  let g : Bool → ℝ → ℝ≥0∞ := fun b _ => if b then 1 else 0
  have hS : MeasurableSet {ω | r.action n ω = true} :=
    r.measurable_action n (measurableSet_singleton true)
  have hT : MeasurableSet {ω | (policyC m β η).plannerBelief n ω > cutoffFloor β η n} :=
    measurableSet_lt measurable_const ((policyC m β η).measurable_planner n)
  have e : m.lowLaw {ω | r.action n ω = true} = ∫⁻ ω, g (r.action n ω) (ν ω) ∂law m false := by
    rw [← lintegral_indicator_one hS]
    change _ = ∫⁻ ω, _ ∂m.lowLaw
    congr 1; funext ω
    simp only [g, Set.indicator, Set.mem_setOf_eq]
    cases r.action n ω <;> simp
  rw [e, lintegral_action hcont r false n ν (social_meas_before r n) g (fun b => measurable_const)]
  change ∫⁻ ω, _ ∂m.lowLaw ≤ _
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (highCDF m (cutoffFloor β η n)) +
        {ω | (policyC m β η).plannerBelief n ω > cutoffFloor β η n}.indicator 1 ω)
          ∂m.lowLaw := by
        apply lintegral_mono; intro ω
        simp only [g, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, mul_one]
        by_cases hν : ν ω > cutoffFloor β η n
        · rw [Set.indicator_of_mem (show ω ∈ {ω | (policyC m β η).plannerBelief n ω >
            cutoffFloor β η n} from hν), Pi.one_apply]
          have hF := cdf_nonneg m false (realizedCutoff (policyC m β η) (schemeC β η hc) n ω)
          exact (ENNReal.ofReal_le_one.2 (by linarith)).trans le_add_self
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | (policyC m β η).plannerBelief n ω >
            cutoffFloor β η n} from hν), add_zero]
          change ENNReal.ofReal (1 - lowCDF m (cutC β η n (ν ω))) ≤ _
          have h0 : 0 < ν ω := expit_pos _
          have h1 : ν ω < 1 := expit_lt_one _
          rw [cutC_eq (hc n) h0 h1, clamp_low hc12 (not_lt.1 hν),
            symm_high hsymm hc0.le (by linarith)]
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hT]

lemma budget_step (n : ℕ) (hc0 : 0 < cutoffFloor β η n) (hc12 : cutoffFloor β η n < 1 / 2) :
    2⁻¹ * (2⁻¹ * m.highLaw {ω | 1 - cutoffFloor β η n / 3 ≤
        (policyC m β η).plannerBelief n ω}) ≤
      ∫⁻ ω, ENNReal.ofReal (offeredMagnitude (policyC m β η) (schemeC β η hc) n ω)
        ∂priorLaw m := by
  set S := {ω | 1 - cutoffFloor β η n / 3 ≤ (policyC m β η).plannerBelief n ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const ((policyC m β η).measurable_planner n)
  have hprior : 2⁻¹ * m.highLaw S ≤ priorLaw m S := by
    simp only [priorLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left le_self_add zero_le
  calc 2⁻¹ * (2⁻¹ * m.highLaw S) ≤ 2⁻¹ * priorLaw m S :=
        mul_le_mul_of_nonneg_left hprior zero_le
    _ = ∫⁻ ω, S.indicator (fun _ => (2⁻¹ : ℝ≥0∞)) ω ∂priorLaw m := by
        rw [lintegral_indicator_const hS]
    _ ≤ _ := by
        apply lintegral_mono; intro ω
        by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω]
          have : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
            rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
              one_div]
          rw [this]
          exact ENNReal.ofReal_le_ofReal (offer_big hc0 hc12 hω (expit_lt_one _))
        · rw [Set.indicator_of_notMem hω]; exact zero_le

end process

end SocialLearningInefficiency.Main.Infra


noncomputable section
open Filter Set
open scoped Topology Nat

namespace SocialLearningInefficiency.Main.Infra

lemma summable_rpow_mul_exp_neg {a K q : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hq : 0 < q) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ a * Real.exp (-(K * (n : ℝ) ^ q))) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, a + 2 ≤ q * j := by
    refine ⟨⌈(a + 2) / q⌉₊, ?_⟩
    have := Nat.le_ceil ((a + 2) / q)
    rw [div_le_iff₀ hq] at this; linarith
  apply (summable_nat_add_iff 1).1
  set C : ℝ := 2 ^ a * (j ! : ℝ) / K ^ j
  have hC : 0 ≤ C := by positivity
  have hs : Summable (fun n : ℕ => C * ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1))
    refine (h.mul_left C).congr fun n => ?_
    push_cast; ring_nf
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  push_cast
  set x : ℝ := (n : ℝ) + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hx0 : 0 < x := by linarith
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx0 q
  have hfact : (K * x ^ q) ^ j / (j ! : ℝ) ≤ Real.exp (K * x ^ q) :=
    Real.pow_div_factorial_le_exp (K * x ^ q) (by positivity) j
  have hpow : (K * x ^ q) ^ j = K ^ j * x ^ (q * j) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ q), ← Real.rpow_mul hx0.le]
  have hexp : Real.exp (-(K * x ^ q)) ≤ (j ! : ℝ) / (K ^ j * x ^ (q * j)) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    rw [hpow] at hfact
    rw [div_le_iff₀ (by positivity)] at hfact
    linarith
  have h2 : (x + 1) ^ a ≤ 2 ^ a * x ^ a := by
    rw [← Real.mul_rpow (by norm_num) hx0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) ha
  have hdecay : x ^ a / x ^ (q * j) ≤ x ^ (-2 : ℝ) := by
    rw [← Real.rpow_sub hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  calc (x + 1) ^ a * Real.exp (-(K * x ^ q))
      ≤ (2 ^ a * x ^ a) * ((j ! : ℝ) / (K ^ j * x ^ (q * j))) :=
        mul_le_mul h2 hexp (Real.exp_pos _).le (by positivity)
    _ = C * (x ^ a / x ^ (q * j)) := by simp only [C]; field_simp
    _ ≤ C * x ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hdecay hC

lemma cutoffFloor_pos {β η : ℝ} (hη : 0 < η) (n : ℕ) : 0 < cutoffFloor β η n := by
  unfold cutoffFloor
  exact mul_pos hη (Real.rpow_pos_of_pos (by positivity) _)

lemma cutoffFloor_le {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (n : ℕ) : cutoffFloor β η n ≤ η := by
  unfold cutoffFloor
  have : Real.rpow ((n : ℝ) + 1) (-1 / β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by
      have : 0 < 1 / β := by positivity
      rw [neg_div]; linarith)
  nlinarith

lemma cutoffFloor_tendsto {β η : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => cutoffFloor β η n) atTop (𝓝 0) := by
  unfold cutoffFloor
  have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / β))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by positivity)
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := (h1.comp h2).const_mul η
  simp only [mul_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp, neg_div]
  rfl

lemma cutoffFloor_rpow {α β η : ℝ} (hη : 0 < η) (n : ℕ) :
    Real.rpow (cutoffFloor β η n) α = η ^ α * ((n : ℝ) + 1) ^ (-(α / β)) := by
  unfold cutoffFloor
  change (η * ((n : ℝ) + 1) ^ (-1 / β)) ^ α = _
  rw [Real.mul_rpow hη.le (by positivity), ← Real.rpow_mul (by positivity)]
  congr 2; ring

/-- The summability estimate at the heart of Lemma 6. -/
theorem lemma6_series {α β η κ : ℝ} (hα : 0 < α) (hβα : α < β) (hη : 0 < η) (hη2 : η < 1 / 2)
    (hκ : 0 < κ) (N0 : ℕ) :
    Summable (fun n : ℕ => Real.exp (logOdds (1 - cutoffFloor β η n) / 2 -
      ∑ i ∈ Finset.range (n - N0), κ * Real.rpow (cutoffFloor β η (N0 + i)) α)) := by
  have hβ : 0 < β := hα.trans hβα
  set pp := α / β with hpp
  have hp0 : 0 < pp := div_pos hα hβ
  have hp1 : pp < 1 := by rw [div_lt_one hβ]; exact hβα
  set K := κ * η ^ α / 2 with hK
  have hK0 : 0 < K := by positivity
  set a := 1 / (2 * β)
  have ha : 0 ≤ a := by positivity
  have hS := (summable_rpow_mul_exp_neg ha hK0 (sub_pos.2 hp1)).mul_left (η ^ (-(1 / 2 : ℝ)))
  apply (summable_nat_add_iff (2 * N0 + 1)).1
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_nat_add_iff (2 * N0 + 1)).2 hS)
  set N := n + (2 * N0 + 1) with hN
  have hNpos : (0 : ℝ) < N := by positivity
  set c := cutoffFloor β η N
  have hc0 : 0 < c := cutoffFloor_pos hη N
  have hc1 : c ≤ η := cutoffFloor_le hβ hη N
  -- bound on the log odds term
  have hlog : logOdds (1 - c) ≤ -Real.log η + (1 / β) * Real.log ((N : ℝ) + 1) := by
    unfold logOdds
    rw [sub_sub_cancel]
    have h1 : Real.log ((1 - c) / c) ≤ Real.log (1 / c) :=
      Real.log_le_log (div_pos (by linarith) hc0) (div_le_div_of_nonneg_right (by linarith) hc0.le)
    have h2 : Real.log (1 / c) = -Real.log η + (1 / β) * Real.log ((N : ℝ) + 1) := by
      simp only [c, cutoffFloor, Real.rpow_eq_pow]
      rw [one_div, Real.log_inv, Real.log_mul hη.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity)]
      ring
    linarith
  -- lower bound on the sum
  have hd : (N - N0 : ℕ) = n + N0 + 1 := by omega
  have hsum : K * (N : ℝ) ^ (1 - pp) ≤
      ∑ i ∈ Finset.range (N - N0), κ * Real.rpow (cutoffFloor β η (N0 + i)) α := by
    have hterm : ∀ i ∈ Finset.range (N - N0),
        κ * η ^ α * (N : ℝ) ^ (-pp) ≤ κ * Real.rpow (cutoffFloor β η (N0 + i)) α := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [cutoffFloor_rpow hη, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      have : N0 + i + 1 ≤ N := by omega
      exact_mod_cast this
    have := Finset.card_nsmul_le_sum _ _ _ hterm
    rw [Finset.card_range, nsmul_eq_mul] at this
    refine le_trans ?_ this
    rw [hd]
    have hN1 : (N : ℝ) ≤ 2 * ((n + N0 + 1 : ℕ) : ℝ) := by
      have : N ≤ 2 * (n + N0 + 1) := by omega
      exact_mod_cast this
    have e : (N : ℝ) ^ (1 - pp) = (N : ℝ) * (N : ℝ) ^ (-pp) := by
      rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_mul_inv]
    rw [e]
    have hNp : 0 ≤ (N : ℝ) ^ (-pp) := by positivity
    have hk : 0 ≤ κ * η ^ α * (N : ℝ) ^ (-pp) / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hN1 hk
    simp only [K]
    nlinarith
  calc Real.exp (logOdds (1 - c) / 2 -
        ∑ i ∈ Finset.range (N - N0), κ * Real.rpow (cutoffFloor β η (N0 + i)) α)
      ≤ Real.exp ((-Real.log η + (1 / β) * Real.log ((N : ℝ) + 1)) / 2 -
          K * (N : ℝ) ^ (1 - pp)) := by
        apply Real.exp_le_exp.2; linarith
    _ = η ^ (-(1 / 2 : ℝ)) * (((N : ℝ) + 1) ^ a * Real.exp (-(K * (N : ℝ) ^ (1 - pp)))) := by
        rw [Real.rpow_def_of_pos hη (-(1 / 2 : ℝ)),
          Real.rpow_def_of_pos (show (0 : ℝ) < (N : ℝ) + 1 by positivity) a, ← Real.exp_add,
          ← Real.exp_add]
        congr 1; simp only [a]; ring

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}

lemma cutoffFloor_div3 (β η : ℝ) (n : ℕ) : cutoffFloor β (η / 3) n = cutoffFloor β η n / 3 := by
  unfold cutoffFloor; ring

lemma cut_bounds_C {β η : ℝ} (hc : ∀ n, cutoffFloor β η n < 1)
    (hc12 : ∀ n, cutoffFloor β η n < 1 / 2) (n : ℕ) (ω : Ω) :
    cutoffFloor β η n ≤ realizedCutoff (policyC m β η) (schemeC β η hc) n ω ∧
      realizedCutoff (policyC m β η) (schemeC β η hc) n ω ≤ 1 - cutoffFloor β η n := by
  change cutoffFloor β η n ≤ cutC β η n (expit (LC m β η n ω)) ∧
    cutC β η n (expit (LC m β η n ω)) ≤ 1 - cutoffFloor β η n
  rw [cutC_eq (hc n) (expit_pos _) (expit_lt_one _)]
  exact clamp_bounds (hc12 n) (expit_pos _) (expit_lt_one _)

lemma summable_shift_rpow {γ : ℝ} (hγ : 1 < γ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-γ)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -γ < -1))
  refine h.congr fun n => ?_
  push_cast; rfl

/-- Theorem 2 (arXiv:2602.08812v2, p. 12), local proof. -/
theorem theorem2_main {α : ℝ} (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m) (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (halpha : 1 ≤ α) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ),
        FullDisclosure p ∧ EfficientLearning r ∧ budget m p τ = ⊤ ∧
          expenditure m r < ENNReal.ofReal ε := by
  intro ε hε
  have hα : 0 < α := htail.1
  have hpos := cdfPos_of hcont hbayes hsymm htail
  obtain ⟨⟨cl, Cl, δl, hcl, hclC, hδl, hl⟩, ⟨ch, Ch, δh, hch, hchC, hδh, hh⟩⟩ :=
    lemma_3 m α hcont hbayes hsymm htail
  set β : ℝ := α + 1 / 2 with hβdef
  have hβ : 0 < β := by linarith
  have hβα : α < β := by linarith
  set γ : ℝ := (α + 1) / β with hγdef
  have hγ : 1 < γ := by rw [hγdef, lt_div_iff₀ hβ]; linarith
  have hS := summable_shift_rpow hγ
  set S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-γ)
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  set K0 : ℝ := Ch + Cl
  have hK0 : 0 ≤ K0 := by linarith
  set η : ℝ := min (min (1 / 4) (min δh δl / 2)) (ε / (2 * (K0 * S + 1))) with hηdef
  have hTpos : 0 < 2 * (K0 * S + 1) := by positivity
  have hη0 : 0 < η := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hη14 : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηδ : η ≤ min δh δl / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηδh : η < δh := by
    have := min_le_left δh δl; linarith [lt_min hδh hδl]
  have hηδl : η < δl := by
    have := min_le_right δh δl; linarith [lt_min hδh hδl]
  have hηε : η ≤ ε / (2 * (K0 * S + 1)) := min_le_right _ _
  set c : ℕ → ℝ := cutoffFloor β η with hcdef
  have hc0 : ∀ n, 0 < c n := cutoffFloor_pos hη0
  have hcη : ∀ n, c n ≤ η := cutoffFloor_le hβ hη0
  have hc12 : ∀ n, c n < 1 / 2 := fun n => by linarith [hcη n]
  have hc : ∀ n, cutoffFloor β η n < 1 := fun n => by linarith [hcη n]
  -- the per-time expenditure bound
  set f : ℕ → ℝ := fun n => K0 * η ^ (α + 1) * ((n : ℝ) + 1) ^ (-γ) with hfdef
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hfs : Summable f := hS.mul_left _
  have hbound : ∀ n, highCDF m (c n) + c n * lowCDF m (c n) ≤ f n := by
    intro n
    have hrp : Real.rpow (c n) (α + 1) = η ^ (α + 1) * ((n : ℝ) + 1) ^ (-γ) :=
      cutoffFloor_rpow hη0 n
    have h1 := (hh (c n) (hc0 n) ((hcη n).trans_lt hηδh)).2
    have h2 := (hl (c n) (hc0 n) ((hcη n).trans_lt hηδl)).2
    have h3 : Real.rpow (c n) (α + 1) = Real.rpow (c n) α * c n := by
      simp only [Real.rpow_eq_pow]; exact Real.rpow_add_one (hc0 n).ne' α
    have h4 : c n * lowCDF m (c n) ≤ Cl * Real.rpow (c n) (α + 1) := by
      rw [h3]; nlinarith [hc0 n]
    simp only [hfdef]
    rw [mul_assoc, ← hrp]; nlinarith
  have hFsum : ∑' n, ENNReal.ofReal (highCDF m (c n)) < ⊤ := by
    calc ∑' n, ENNReal.ofReal (highCDF m (c n)) ≤ ∑' n, ENNReal.ofReal (f n) :=
          ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (by
            have := hbound n
            have : 0 ≤ c n * lowCDF m (c n) := mul_nonneg (hc0 n).le (lowCDF_mem m _).1
            linarith)
      _ = ENNReal.ofReal (∑' n, f n) := (ENNReal.ofReal_tsum_of_nonneg hf0 hfs).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have h6 := lemma_6 m α β η hcont hbayes hsymm htail hβα ⟨hη0, by linarith⟩ (policyC m β η)
    (schemeC β η hc) (processC m β η hc) (fun n ω => rfl) (cut_bounds_C hc hc12)
  refine ⟨policyC m β η, schemeC β η hc, processC m β η hc, fun n ω => rfl, ?_, ?_, ?_⟩
  · -- efficient learning
    unfold EfficientLearning expectedTotalMistakes mistakeProbability
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ENNReal.half_le_self.trans
      (add_le_add (mist_high hc hcont n (hc12 n)) (mist_low hc hcont hsymm n (hc0 n) (hc12 n))))
      ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hFsum, h6.1⟩,
      ENNReal.add_lt_top.2 ⟨hFsum, h6.2⟩⟩
  · -- infinite budget
    have hc' : ∀ n, cutoffFloor β (η / 3) n ≤ cutoffFloor β η n := fun n => by
      rw [cutoffFloor_div3]; linarith [hc0 n]
    have h6' := lemma_6 m α β (η / 3) hcont hbayes hsymm htail hβα ⟨by positivity, by linarith⟩
      (policyC m β η) (schemeC β η hc) (processC m β η hc) (fun n ω => rfl) (fun n ω => by
        obtain ⟨a, b⟩ := cut_bounds_C (m := m) hc hc12 n ω
        exact ⟨(hc' n).trans a, b.trans (by linarith [hc' n])⟩)
    simp only [cutoffFloor_div3] at h6'
    set A : ℕ → Set Ω := fun n => {ω | 1 - cutoffFloor β η n / 3 ≤
      (policyC m β η).plannerBelief n ω}
    have hA : ∀ n, MeasurableSet (A n) := fun n =>
      measurableSet_le measurable_const ((policyC m β η).measurable_planner n)
    have hAc : ∀ n, (A n)ᶜ = {ω | (policyC m β η).plannerBelief n ω < 1 - cutoffFloor β η n / 3} :=
      fun n => by ext ω; simp only [A, Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
    have hsumA : ∑' n, m.highLaw (A n) = ⊤ := by
      by_contra hne
      have h1 : ∑' n, (m.highLaw (A n) + m.highLaw (A n)ᶜ) = ⊤ := by
        simp_rw [measure_add_measure_compl (hA _), measure_univ]
        exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
      rw [ENNReal.tsum_add] at h1
      simp_rw [hAc] at h1
      exact (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, h6'.1⟩).ne h1
    unfold budget
    apply eq_top_iff.2
    calc (⊤ : ℝ≥0∞) = 2⁻¹ * (2⁻¹ * ∑' n, m.highLaw (A n)) := by
          rw [hsumA, ENNReal.mul_top (by simp), ENNReal.mul_top (by simp)]
      _ = ∑' n, 2⁻¹ * (2⁻¹ * m.highLaw (A n)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := ENNReal.tsum_le_tsum fun n => budget_step hc n (hc0 n) (hc12 n)
  · -- small expenditure
    unfold expenditure
    have hηpow : η ^ (α + 1) ≤ η := by
      have := Real.rpow_le_rpow_of_exponent_ge hη0 (by linarith) (by linarith : (1 : ℝ) ≤ α + 1)
      rwa [Real.rpow_one] at this
    have hsum : ∑' n, f n = K0 * η ^ (α + 1) * S := by
      simp only [hfdef]; rw [tsum_mul_left]
    have hlt : K0 * η ^ (α + 1) * S < ε := by
      have h1 := (le_div_iff₀ hTpos).1 hηε
      have h2 : K0 * η ^ (α + 1) * S ≤ K0 * S * η := by
        have : 0 ≤ K0 * S := mul_nonneg hK0 hS0
        nlinarith
      nlinarith
    calc ∑' n, ∫⁻ ω, ENNReal.ofReal (paidTransfer (processC m β η hc) n ω) ∂priorLaw m
        ≤ ∑' n, ENNReal.ofReal (f n) := ENNReal.tsum_le_tsum fun n =>
          (exp_step hc hcont hpos hsymm n (hc0 n) (hc12 n)).trans
            (ENNReal.ofReal_le_ofReal (hbound n))
      _ = ENNReal.ofReal (∑' n, f n) := (ENNReal.ofReal_tsum_of_nonneg hf0 hfs).symm
      _ < ENNReal.ofReal ε := by
          rw [hsum]; exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hlt

end SocialLearningInefficiency.Main.Infra


open SocialLearningInefficiency.Main

theorem solution {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (halpha : 1 ≤ α) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ),
        FullDisclosure p ∧ EfficientLearning r ∧ budget m p τ = ⊤ ∧
          expenditure m r < ENNReal.ofReal ε :=
  SocialLearningInefficiency.Main.Infra.theorem2_main hcont hbayes hsymm htail halpha

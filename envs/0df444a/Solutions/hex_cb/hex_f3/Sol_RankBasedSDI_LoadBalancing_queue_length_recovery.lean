-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.queue_length_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:18:57.101449+00:00
-- url     : https://prove2.me/submissions/420e2e89-5307-4524-9279-5ac05b791d20

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_hr
open RankBasedSDI.LoadBalancing

/-- `f` agrees `P`-a.s. with an `m`-measurable function. -/
def AEM {Ω β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) (f : Ω → β) : Prop :=
  ∃ g : Ω → β, Measurable[m] g ∧ f =ᵐ[P] g

theorem meas_pi_aux {Ω ι : Type*} [m : MeasurableSpace Ω] {β' : ι → Type*}
    [∀ i, MeasurableSpace (β' i)] {g : ∀ i, Ω → β' i} (hg : ∀ i, Measurable (g i)) :
    Measurable (fun ω i => g i ω) := measurable_pi_lambda _ hg

theorem AEM.mono {Ω β : Type*} {m m' : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} (hmm : m ≤ m') {f : Ω → β} (hf : AEM m P f) : AEM m' P f := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, hg.mono hmm le_rfl, hfg⟩

/-- The σ-algebra of sets that agree a.s. with an `m`-measurable set. -/
def aeSigma {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) :
    MeasurableSpace Ω where
  MeasurableSet' B := ∃ B', MeasurableSet[m] B' ∧ B =ᵐ[P] B'
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, EventuallyEq.rfl⟩
  measurableSet_compl := fun _ ⟨B', h1, h2⟩ => ⟨B'ᶜ, h1.compl, h2.compl⟩
  measurableSet_iUnion := fun f hf => by
    choose g hg1 hg2 using hf
    exact ⟨⋃ i, g i, MeasurableSet.iUnion hg1, Filter.EventuallyEq.countable_iUnion hg2⟩

section
variable {Ω β γ : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [MeasurableSpace β]
  [MeasurableSpace γ] {P : Measure Ω}

theorem AEM.of_meas {f : Ω → β} (hf : Measurable[m] f) : AEM m P f := ⟨f, hf, EventuallyEq.rfl⟩

variable {m}

theorem AEM.congr {f g : Ω → β} (hf : AEM m P f) (h : g =ᵐ[P] f) : AEM m P g := by
  obtain ⟨f', hf', hff'⟩ := hf
  exact ⟨f', hf', h.trans hff'⟩


theorem AEM.comp {f : Ω → β} (hf : AEM m P f) {h : β → γ} (hh : Measurable h) :
    AEM m P (fun ω => h (f ω)) := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨fun ω => h (g ω), hh.comp hg, hfg.fun_comp h⟩

theorem AEM.prodMk {f : Ω → β} {g : Ω → γ} (hf : AEM m P f) (hg : AEM m P g) :
    AEM m P (fun ω => (f ω, g ω)) := by
  obtain ⟨f', hf', hff'⟩ := hf
  obtain ⟨g', hg', hgg'⟩ := hg
  exact ⟨fun ω => (f' ω, g' ω), hf'.prodMk hg', hff'.prodMk hgg'⟩

theorem AEM.pi {ι : Type*} [Countable ι] {β' : ι → Type*} [∀ i, MeasurableSpace (β' i)]
    {f : ∀ i, Ω → β' i} (hf : ∀ i, AEM m P (f i)) : AEM m P (fun ω i => f i ω) := by
  choose g hg hfg using hf
  refine ⟨fun ω i => g i ω, meas_pi_aux (m := m) hg, ?_⟩
  filter_upwards [ae_all_iff.2 hfg] with ω hω
  funext i; exact hω i

theorem AEM.comp₂ {δ : Type*} [MeasurableSpace δ] {f : Ω → β} {g : Ω → γ} (hf : AEM m P f)
    (hg : AEM m P g) {h : β → γ → δ} (hh : Measurable (fun p : β × γ => h p.1 p.2)) :
    AEM m P (fun ω => h (f ω) (g ω)) :=
  (hf.prodMk hg).comp hh

theorem AEM.add {f g : Ω → ℝ} (hf : AEM m P f) (hg : AEM m P g) : AEM m P (fun ω => f ω + g ω) :=
  hf.comp₂ hg (by fun_prop)

theorem AEM.sub {f g : Ω → ℝ} (hf : AEM m P f) (hg : AEM m P g) : AEM m P (fun ω => f ω - g ω) :=
  hf.comp₂ hg (by fun_prop)

theorem AEM.mul {f g : Ω → ℝ} (hf : AEM m P f) (hg : AEM m P g) : AEM m P (fun ω => f ω * g ω) :=
  hf.comp₂ hg (by fun_prop)

theorem AEM.const (c : β) : AEM m P (fun _ : Ω => c) := AEM.of_meas m measurable_const

theorem AEM.finset_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEM m P (f i)) :
    AEM m P (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AEM.const (m := m) (P := P) (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem AEM.limit {f : ℕ → Ω → ℝ} (hf : ∀ k, AEM m P (f k)) {g : Ω → ℝ}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => f k ω) atTop (𝓝 (g ω))) : AEM m P g := by
  choose f' hf' hff' using hf
  refine ⟨fun ω => limsup (fun k => f' k ω) atTop, Measurable.limsup hf', ?_⟩
  filter_upwards [ae_all_iff.2 hff', hlim] with ω hω hl
  have : (fun k => f' k ω) = fun k => f k ω := funext fun k => (hω k).symm
  rw [this, hl.limsup_eq]

/-- Picking a member of a countable family at an `m`-measurable index. -/
theorem meas_nat_index {Y : ℕ → Ω → β} (hY : ∀ k, Measurable[m] (Y k)) {K : Ω → ℕ}
    (hK : Measurable[m] K) : Measurable[m] (fun ω => Y (K ω) ω) := by
  have h : Measurable[@Prod.instMeasurableSpace Ω ℕ m _] (fun p : Ω × ℕ => Y p.2 p.1) :=
    @measurable_from_prod_countable_left Ω ℕ β m _ _ _ _ _ (fun k => hY k)
  exact h.comp (measurable_id.prodMk hK)

theorem le_aeSigma : m ≤ aeSigma m P := fun B hB => ⟨B, hB, EventuallyEq.rfl⟩

theorem AEM.meas_aeSigma {f : Ω → β} (hf : AEM m P f) : Measurable[aeSigma m P] f := by
  obtain ⟨g, hg, hfg⟩ := hf
  intro A hA
  refine ⟨g ⁻¹' A, hg hA, ?_⟩
  filter_upwards [hfg] with ω h
  change (ω ∈ f ⁻¹' A) = (ω ∈ g ⁻¹' A)
  rw [Set.mem_preimage, Set.mem_preimage, h]

end
theorem cadlag_measurable_max (f : ℝ → ℝ) (hf : IsCadlag f) :
    Measurable (fun s => f (max s 0)) := by
  set g : ℕ → ℝ → ℝ := fun n s => ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) with hg
  have hgm : ∀ n, Measurable (fun s => f (g n s)) := by
    intro n
    have : (fun s => f (g n s)) =
        (fun k : ℕ => f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ∘ (fun s : ℝ => ⌊((n : ℝ) + 1) * s⌋₊) :=
      rfl
    rw [this]
    exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]
  intro s
  have hc := hf.1 (max s 0) (le_max_right _ _)
  refine hc.tendsto.comp ?_
  have hlow : ∀ n : ℕ, max s 0 < g n s := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hg]
    rw [lt_div_iff₀ hn]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs]
      have := Nat.lt_floor_add_one (((n : ℝ) + 1) * s)
      linarith
    · rw [max_eq_right hs]
      have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) := Nat.cast_nonneg _
      linarith
  have hup : ∀ n : ℕ, g n s ≤ max s 0 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    show ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) ≤ max s 0 + 1 / ((n : ℝ) + 1)
    rw [div_le_iff₀ hn]
    have key : (max s 0 + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * max s 0 + 1 := by
      field_simp
    rw [key]
    have : (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * max s 0 := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs]; exact Nat.floor_le (by positivity)
      · rw [max_eq_right hs, Nat.floor_eq_zero.2 (by nlinarith)]; simp
    linarith
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n => (hlow n).le⟩
  have h2 : Tendsto (fun n : ℕ => max s 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (max s 0)) := by
    have := (tendsto_const_nhds (x := max s 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hlow n).le) hup

theorem meas_rankCount {N : ℕ} (i : Fin N) :
    Measurable (fun x : Fin N → ℝ => rankCount x i) := by
  classical
  unfold rankCount
  simp only [Finset.card_filter]
  refine (Finset.measurable_sum _ fun j _ => ?_).add (Finset.measurable_sum _ fun j _ => ?_)
  · exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  · refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hji : j ≤ i
    · simp only [hji, true_and]
      exact measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
    · simp only [hji, false_and, Set.setOf_false, MeasurableSet.empty]

theorem meas_rank {N : ℕ} (i : Fin N) : Measurable (fun x : Fin N → ℝ => rank x i) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x : Fin N → ℝ => rank x i) ⁻¹' {k} =
      (fun x : Fin N → ℝ => rankCount x i - 1) ⁻¹' {k.val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact ((meas_rankCount i).sub_const 1) (measurableSet_singleton _)

theorem p_le_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (r : Fin N) : S.p r ≤ 1 := by
  rw [← S.p_sum]
  exact Finset.single_le_sum (f := S.p) (fun j _ => S.p_nonneg j) (Finset.mem_univ r)

variable {N : ℕ}
/-! ### Interval integrability of the rank-based integrand -/

theorem pint {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (ω : Ω)
    (i : Fin N) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x => S.p (rank (fun j => S.X n j ω x) i)) volume a b := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx =>
    Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)
  have h1 : IntegrableOn q' (Set.uIcc a b) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
      hq'm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
    exact p_le_one S _
  have h2 : IntegrableOn q (Set.uIcc a b) := by
    refine h1.congr_fun (fun x hx => ?_) measurableSet_uIcc
    simp only [hq, hq', max_eq_left (Set.mem_Ici.1 (hsub hx))]
  exact h2.intervalIntegrable

theorem incr_I {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) (ω : Ω) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    0 ≤ (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ∧
      (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ≤ u - s := by
  have hu : 0 ≤ u := hs.trans hsu
  rw [intervalIntegral.integral_interval_sub_left (pint S n ω i 0 u le_rfl hu)
    (pint S n ω i 0 s le_rfl hs)]
  constructor
  · exact intervalIntegral.integral_nonneg hsu (fun x _ => S.p_nonneg _)
  · have := intervalIntegral.integral_mono_on hsu (pint S n ω i s u hs hu)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => p_le_one S _)
    simpa using this

structure CountPath (a : ℝ → ℝ) : Prop where
  zero : a 0 = 0
  nat : ∀ w, 0 ≤ w → ∃ k : ℕ, a w = k
  mono : MonotoneOn a (Set.Ici 0)
  rc : ∀ w, 0 ≤ w → ContinuousWithinAt a (Set.Ici w) w
  unit : ∀ s, 0 < s → ∃ v, 0 ≤ v ∧ v < s ∧ ∀ w ∈ Set.Ico v s, a s ≤ a w + 1

noncomputable def tau (a : ℝ → ℝ) (k : ℕ) : ℝ := sInf {w : ℝ | 0 ≤ w ∧ (k : ℝ) ≤ a w}

theorem tau_spec {a : ℝ → ℝ} (h : CountPath a) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk1 : 1 ≤ k)
    (hkt : (k : ℝ) ≤ a t) :
    0 < tau a k ∧ tau a k ≤ t ∧ a (tau a k) = k ∧ ∀ w, 0 ≤ w → w < tau a k → a w + 1 ≤ k := by
  set T : Set ℝ := {w : ℝ | 0 ≤ w ∧ (k : ℝ) ≤ a w} with hT
  have hne : T.Nonempty := ⟨t, ht, hkt⟩
  have hbdd : BddBelow T := ⟨0, fun w hw => hw.1⟩
  have hτt : tau a k ≤ t := csInf_le hbdd ⟨ht, hkt⟩
  have hτ0 : 0 ≤ tau a k := le_csInf hne fun w hw => hw.1
  have hbelow : ∀ w, 0 ≤ w → w < tau a k → a w + 1 ≤ k := by
    intro w hw0 hwτ
    have hnot : w ∉ T := fun hw => absurd (csInf_le hbdd hw) (not_le.2 hwτ)
    have hlt : a w < k := by
      by_contra hc; exact hnot ⟨hw0, not_lt.1 hc⟩
    obtain ⟨kw, hkw⟩ := h.nat w hw0
    rw [hkw] at hlt ⊢
    have : kw < k := by exact_mod_cast hlt
    have : kw + 1 ≤ k := this
    exact_mod_cast this
  have hge : (k : ℝ) ≤ a (tau a k) := by
    by_contra hc
    push Not at hc
    have hev := (h.rc _ hτ0).eventually (gt_mem_nhds hc)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    obtain ⟨w, hwT, hwu⟩ := exists_lt_of_csInf_lt hne (show tau a k < u from hu)
    have hτw : tau a k ≤ w := csInf_le hbdd hwT
    have := hsub ⟨hτw, hwu⟩
    exact absurd hwT.2 (not_le.2 this)
  have hpos : 0 < tau a k := by
    rcases eq_or_lt_of_le hτ0 with h0 | h0
    · rw [← h0, h.zero] at hge
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    · exact h0
  obtain ⟨v, hv0, hvτ, hv⟩ := h.unit _ hpos
  have h1 := hv v ⟨le_rfl, hvτ⟩
  have h2 := hbelow v hv0 hvτ
  exact ⟨hpos, hτt, le_antisymm (by linarith) hge, hbelow⟩

theorem right_const (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k)
    {x : ℝ} (hx : 0 ≤ x) : ∀ᶠ w in 𝓝[≥] x, f w = f x := by
  have hc : ContinuousWithinAt f (Set.Ici x) x := hf.1 x hx
  have h2 := (hc.tendsto.sub_const (f x)).abs
  simp only [sub_self, abs_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    self_mem_nhdsWithin] with w hw hwx
  obtain ⟨kw, hkw⟩ := hnat w (hx.trans hwx)
  obtain ⟨kx, hkx⟩ := hnat x hx
  rw [hkw, hkx] at hw ⊢
  by_contra hne
  have hne' : (kw : ℤ) - kx ≠ 0 := sub_ne_zero.2 (fun e => hne (by exact_mod_cast e))
  have h1 : (1 : ℝ) ≤ |(((kw : ℤ) - kx : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne'
  push_cast at h1
  linarith


theorem nat_close {x y : ℝ} {k m : ℕ} (hx : x = k) (hy : y = m) (h : |x - y| < 1) : x = y := by
  rw [hx, hy] at h ⊢
  rw [abs_sub_lt_iff] at h
  have h1 : (k : ℝ) < m + 1 := by linarith
  have h2 : (m : ℝ) < k + 1 := by linarith
  have h1' : k < m + 1 := by exact_mod_cast h1
  have h2' : m < k + 1 := by exact_mod_cast h2
  have : k = m := by omega
  rw [this]

theorem left_ev (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k)
    {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ u in 𝓝[<] τ, f u = Function.leftLim f τ := by
  obtain ⟨l, hl⟩ := hf.2 τ hτ
  have hll : Function.leftLim f τ = l := leftLim_eq_of_tendsto hl
  have h2 := (hl.sub_const l).abs
  simp only [sub_self, abs_zero] at h2
  have hev : ∀ᶠ u in 𝓝[<] τ, |f u - l| < 1 / 2 ∧ 0 < u :=
    (h2.eventually (gt_mem_nhds (by norm_num))).and
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ) fun u hu => hu.1 : ∀ᶠ u in 𝓝[<] τ, 0 < u)
  obtain ⟨lo, hlo, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  set u0 := (lo + τ) / 2 with hu0
  have hu0I : u0 ∈ Set.Ioo lo τ := ⟨by rw [hu0]; linarith [Set.mem_Iio.1 hlo],
    by rw [hu0]; linarith [Set.mem_Iio.1 hlo]⟩
  have key : ∀ u ∈ Set.Ioo lo τ, f u = f u0 := by
    intro u hu
    obtain ⟨h1, h1p⟩ := hsub hu
    obtain ⟨h2, h2p⟩ := hsub hu0I
    obtain ⟨k, hk⟩ := hnat u h1p.le
    obtain ⟨m, hm⟩ := hnat u0 h2p.le
    refine nat_close hk hm ?_
    calc |f u - f u0| = |(f u - l) - (f u0 - l)| := by ring_nf
      _ ≤ |f u - l| + |f u0 - l| := abs_sub _ _
      _ < 1 := by linarith
  have hT : Tendsto f (𝓝[<] τ) (𝓝 (f u0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (Set.mem_Iio.1 hlo)] with u hu
    exact (key u hu).symm
  have hl0 : l = f u0 := tendsto_nhds_unique hl hT
  filter_upwards [Ioo_mem_nhdsLT (Set.mem_Iio.1 hlo)] with u hu
  rw [hll, key u hu, hl0]

theorem left_ev_tuple {N : ℕ} (x : Fin N → ℝ → ℝ) (hcad : ∀ j, IsCadlag (x j))
    (hnat : ∀ j w, 0 ≤ w → ∃ k : ℕ, x j w = k) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ u in 𝓝[<] τ, (fun j => x j u) = fun j => Function.leftLim (x j) τ := by
  have := eventually_all.2 fun j => left_ev (x j) (hcad j) (hnat j) hτ
  exact this.mono fun u hu => funext hu

theorem jump_countable (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k) :
    {v : ℝ | 0 < v ∧ Function.leftLim f v ≠ f v}.Countable := by
  set J := {v : ℝ | 0 < v ∧ Function.leftLim f v ≠ f v} with hJ
  have hq : ∀ v : J, ∃ q : ℚ, (v : ℝ) < q ∧ ∀ w ∈ Set.Icc (v : ℝ) q, f w = f v := by
    intro v
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (right_const f hf hnat v.2.1.le)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Set.mem_Ioi.1 hu)
    exact ⟨q, hq1, fun w hw => hsub ⟨hw.1, lt_of_le_of_lt hw.2 hq2⟩⟩
  choose qf hqf using hq
  have key : ∀ v w : J, (v : ℝ) < w → qf v = qf w → False := by
    intro v w hlt heq
    have hw_lt : (w : ℝ) < qf v := by rw [heq]; exact (hqf w).1
    have hconst : ∀ z ∈ Set.Ico (v : ℝ) w, f z = f v := fun z hz =>
      (hqf v).2 z ⟨hz.1, hz.2.le.trans hw_lt.le⟩
    have hfw : f w = f v := (hqf v).2 w ⟨hlt.le, hw_lt.le⟩
    have hll : Function.leftLim f w = f v := by
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ico_mem_nhdsLT hlt] with z hz
      exact (hconst z hz).symm
    exact w.2.2 (hll.trans hfw.symm)
  have hinj : Function.Injective qf := by
    intro v w hvw
    rcases lt_trichotomy (v : ℝ) w with h | h | h
    · exact (key v w h hvw).elim
    · exact Subtype.ext h
    · exact (key w v h hvw.symm).elim
  have : Countable J := hinj.countable
  exact Set.countable_coe_iff.1 this

/-! ### Grids -/

noncomputable def gridR (s t : ℝ) (m j : ℕ) : ℝ := s + j * ((t - s) / (m + 1))

noncomputable def phiR (s t : ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  s + ((⌈(v - s) / ((t - s) / (m + 1))⌉₊ : ℝ) - 1) * ((t - s) / (m + 1))

theorem delta_pos {s t : ℝ} (hst : s < t) (m : ℕ) : 0 < (t - s) / ((m : ℝ) + 1) := by
  have : (0 : ℝ) < m + 1 := by positivity
  exact div_pos (by linarith) this

theorem grid_zero (s t : ℝ) (m : ℕ) : gridR s t m 0 = s := by simp [gridR]

theorem grid_last {s t : ℝ} (m : ℕ) : gridR s t m (m + 1) = t := by
  unfold gridR
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem grid_succ (s t : ℝ) (m j : ℕ) :
    gridR s t m (j + 1) - gridR s t m j = (t - s) / (m + 1) := by
  unfold gridR; push_cast; ring

theorem grid_mono {s t : ℝ} (hst : s ≤ t) (m : ℕ) : Monotone (gridR s t m) := by
  intro j k hjk
  unfold gridR
  have : (0 : ℝ) ≤ (t - s) / (m + 1) := div_nonneg (by linarith) (by positivity)
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

theorem grid_ge {s t : ℝ} (hst : s ≤ t) (m j : ℕ) : s ≤ gridR s t m j := by
  have := grid_mono hst m (Nat.zero_le j); rwa [grid_zero] at this

theorem phi_bounds {s t : ℝ} (hst : s < t) (m : ℕ) {v : ℝ} (hv : s < v) :
    phiR s t m v < v ∧ v - (t - s) / (m + 1) ≤ phiR s t m v := by
  have hΔ := delta_pos hst m
  set Δ := (t - s) / ((m : ℝ) + 1) with hΔd
  set c := (v - s) / Δ with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hΔ.le
  have hcΔ : c * Δ = v - s := by rw [hc]; field_simp
  have h1 := Nat.le_ceil c
  have h2 := Nat.ceil_lt_add_one hc0
  unfold phiR
  rw [← hΔd, ← hc]
  constructor <;> nlinarith

theorem phi_grid {s t : ℝ} (hst : s < t) (m j : ℕ) {v : ℝ} (h1 : gridR s t m j < v)
    (h2 : v ≤ gridR s t m (j + 1)) : phiR s t m v = gridR s t m j := by
  have hΔ := delta_pos hst m
  set Δ := (t - s) / ((m : ℝ) + 1) with hΔd
  have hc : ⌈(v - s) / Δ⌉₊ = j + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero j)]
    unfold gridR at h1 h2
    rw [← hΔd] at h1 h2
    push_cast at h2 ⊢
    try simp only [Nat.add_sub_cancel]
    constructor
    · rw [lt_div_iff₀ hΔ]; linarith
    · rw [div_le_iff₀ hΔ]; linarith
  unfold phiR gridR
  rw [← hΔd, hc]
  push_cast
  ring

theorem phi_tendsto {s t : ℝ} (hst : s < t) {v : ℝ} (hv : s < v) :
    Tendsto (fun m => phiR s t m v) atTop (𝓝[<] v) := by
  have hΔ : Tendsto (fun m : ℕ => (t - s) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t - s)
    simpa [div_eq_mul_inv] using this
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => (phi_bounds hst m hv).1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m : ℕ => v - (t - s) / ((m : ℝ) + 1))
    (h := fun _ => v) ?_ tendsto_const_nhds (fun m => (phi_bounds hst m hv).2)
    (fun m => (phi_bounds hst m hv).1.le)
  simpa using (tendsto_const_nhds (x := v)).sub hΔ

theorem phi_meas (s t : ℝ) (m : ℕ) {β : Type*} [MeasurableSpace β] (G : ℝ → β) :
    Measurable (fun v => G (phiR s t m v)) := by
  have : (fun v => G (phiR s t m v)) = (fun k : ℕ => G (s + ((k : ℝ) - 1) * ((t - s) / (m + 1))))
      ∘ (fun v => ⌈(v - s) / ((t - s) / (m + 1))⌉₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Nat.measurable_ceil.comp
    ((measurable_id.sub_const s).div_const _))

/-! ### Jump-sum identity -/

theorem sum_Ioc_split (G : ℕ → ℝ) (b : ℕ → ℕ) (hb : Monotone b) (M : ℕ) :
    ∑ k ∈ Finset.Ioc (b 0) (b M), G k =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.Ioc (b j) (b (j + 1)), G k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive _ (hb (Nat.zero_le M)) (hb (Nat.le_succ M))]

theorem floor_cast {a : ℝ → ℝ} (h : CountPath a) {w : ℝ} (hw : 0 ≤ w) : (⌊a w⌋₊ : ℝ) = a w := by
  obtain ⟨k, hk⟩ := h.nat w hw
  rw [hk, Nat.floor_natCast]

theorem tau_between {a : ℝ → ℝ} (h : CountPath a) {u u' : ℝ} (hu : 0 ≤ u) (huu : u ≤ u') {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊a u⌋₊ ⌊a u'⌋₊) : u < tau a k ∧ tau a k ≤ u' := by
  rw [Finset.mem_Ioc] at hk
  have hk1 : 1 ≤ k := by omega
  have hku' : (k : ℝ) ≤ a u' := by
    rw [← floor_cast h (hu.trans huu)]; exact_mod_cast hk.2
  obtain ⟨hτ0, hτu', hτk, -⟩ := tau_spec h (hu.trans huu) hk1 hku'
  refine ⟨?_, hτu'⟩
  by_contra hc
  push Not at hc
  have := h.mono (Set.mem_Ici.2 hτ0.le) (Set.mem_Ici.2 hu) hc
  rw [hτk, ← floor_cast h hu] at this
  have : k ≤ ⌊a u⌋₊ := by exact_mod_cast this
  omega

theorem jump_identity {a : ℝ → ℝ} (h : CountPath a) (F : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), F (gridR s t m j) * (a (gridR s t m (j + 1)) - a (gridR s t m j)) =
      ∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊, F (phiR s t m (tau a k)) := by
  set b : ℕ → ℕ := fun j => ⌊a (gridR s t m j)⌋₊ with hb
  have hg0 : ∀ j, 0 ≤ gridR s t m j := fun j => hs.trans (grid_ge hst.le m j)
  have hbm : Monotone b := by
    intro j k hjk
    exact Nat.floor_le_floor (h.mono (Set.mem_Ici.2 (hg0 j)) (Set.mem_Ici.2 (hg0 k))
      (grid_mono hst.le m hjk))
  have hb0 : b 0 = ⌊a s⌋₊ := by simp only [hb, grid_zero]
  have hbM : b (m + 1) = ⌊a t⌋₊ := by simp only [hb, grid_last]
  rw [← hb0, ← hbM, sum_Ioc_split _ b hbm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hin : ∀ k ∈ Finset.Ioc (b j) (b (j + 1)), F (phiR s t m (tau a k)) = F (gridR s t m j) := by
    intro k hk
    obtain ⟨h1, h2⟩ := tau_between h (hg0 j) (grid_mono hst.le m (Nat.le_succ j)) hk
    rw [phi_grid hst m j h1 h2]
  rw [Finset.sum_congr rfl hin, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
    Nat.cast_sub (hbm (Nat.le_succ j)), hb]
  simp only
  rw [floor_cast h (hg0 _), floor_cast h (hg0 _)]
  ring

theorem cdiff {a : ℝ → ℝ} (h : CountPath a) (G : ℕ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∑ k ∈ Finset.Icc 1 ⌊a t⌋₊, G k - ∑ k ∈ Finset.Icc 1 ⌊a s⌋₊, G k =
      ∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊, G k := by
  have hI : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [hI, hI, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
    (Nat.floor_le_floor (h.mono (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hs.trans hst)) hst))]
  ring

/-! ### Riemann-sum identity -/

theorem riemann_identity (F : ℝ → ℝ) {s t : ℝ} (hst : s < t) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), F (gridR s t m j) * ((t - s) / (m + 1)) =
      ∫ v in s..t, F (phiR s t m v) := by
  have hpiece : ∀ j, Set.EqOn (fun _ => F (gridR s t m j)) (fun v => F (phiR s t m v))
      (Set.uIoc (gridR s t m j) (gridR s t m (j + 1))) := by
    intro j v hv
    rw [Set.uIoc_of_le (grid_mono hst.le m (Nat.le_succ j))] at hv
    simp only
    rw [phi_grid hst m j hv.1 hv.2]
  have hint : ∀ k < m + 1, IntervalIntegrable (fun v => F (phiR s t m v)) volume
      (gridR s t m k) (gridR s t m (k + 1)) :=
    fun k _ => IntervalIntegrable.congr (hpiece k) intervalIntegrable_const
  have h := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [grid_zero, grid_last] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => hpiece j hv),
    intervalIntegral.integral_const, grid_succ,
    smul_eq_mul, mul_comm]

/-! ### The two limits -/

theorem det_limits {N : ℕ} {a : ℝ → ℝ} (ha : CountPath a) (x : Fin N → ℝ → ℝ)
    (hcad : ∀ j, IsCadlag (x j)) (hnat : ∀ j w, 0 ≤ w → ∃ k : ℕ, x j w = k)
    (F : (Fin N → ℝ) → ℝ) (hF : ∀ y, |F y| ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun m => ∑ j ∈ Finset.range (m + 1), F (fun l => x l (gridR s t m j)) *
        (a (gridR s t m (j + 1)) - a (gridR s t m j))) atTop
      (𝓝 (∑ k ∈ Finset.Icc 1 ⌊a t⌋₊, F (fun l => Function.leftLim (x l) (tau a k)) -
        ∑ k ∈ Finset.Icc 1 ⌊a s⌋₊, F (fun l => Function.leftLim (x l) (tau a k)))) ∧
    Tendsto (fun m => ∑ j ∈ Finset.range (m + 1), F (fun l => x l (gridR s t m j)) *
        ((t - s) / (m + 1))) atTop (𝓝 (∫ v in s..t, F (fun l => x l v))) := by
  have hconv : ∀ v, s < v → Tendsto (fun m => F (fun l => x l (phiR s t m v))) atTop
      (𝓝 (F (fun l => Function.leftLim (x l) v))) := by
    intro v hv
    refine tendsto_const_nhds.congr' ?_
    have := (phi_tendsto hst hv).eventually (left_ev_tuple x hcad hnat (hs.trans_lt hv))
    exact this.mono fun m hm => by simp only at hm ⊢; rw [hm]
  constructor
  · simp_rw [jump_identity ha (fun v => F (fun l => x l v)) hs hst, cdiff ha _ hs hst.le]
    refine tendsto_finsetSum _ fun k hk => hconv _ ?_
    exact (tau_between ha hs hst.le hk).1
  · simp_rw [riemann_identity (fun v => F (fun l => x l v)) hst]
    have hlim : Tendsto (fun m => ∫ v in s..t, F (fun l => x l (phiR s t m v))) atTop
        (𝓝 (∫ v in s..t, F (fun l => Function.leftLim (x l) v))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_)
        intervalIntegrable_const ?_
      · exact (phi_meas s t m (fun v => F (fun l => x l v))).aestronglyMeasurable
      · exact Eventually.of_forall fun v _ => by rw [Real.norm_eq_abs]; exact hF _
      · refine Eventually.of_forall fun v hv => hconv v ?_
        rw [Set.uIoc_of_le hst.le] at hv; exact hv.1
    convert hlim using 2
    refine intervalIntegral.integral_congr_ae ?_
    have hJ : (⋃ j, {v : ℝ | 0 < v ∧ Function.leftLim (x j) v ≠ x j v}).Countable :=
      Set.countable_iUnion fun j => jump_countable (x j) (hcad j) (hnat j)
    filter_upwards [hJ.ae_notMem volume] with v hv hvI
    rw [Set.uIoc_of_le hst.le] at hvI
    have hv0 : 0 < v := hs.trans_lt hvI.1
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hv
    congr 1
    funext l
    exact (hv l hv0).symm

theorem pois_shift1 (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} = (r : ℝ) * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

theorem pois_shift2 (r : ℝ≥0) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 2} =
    (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h3 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem pois_one (r : ℝ≥0) : HasSum (fun n ↦ (poissonMeasure r).real {n}) 1 := by
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

theorem pois_mean (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) * (poissonMeasure r).real {n}) (r : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} =
      (r : ℝ) * (poissonMeasure r).real {n} := pois_shift1 r
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left (r : ℝ)

theorem pois_fact2 (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ ((n : ℝ) * ((n : ℝ) - 1)) * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2) := by
  apply (hasSum_nat_add_iff' 2).mp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_mul, zero_add, sub_self, mul_zero, sub_zero]
  have key : ∀ n : ℕ, (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * (poissonMeasure r).real {n + 2} =
      (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
    intro n
    have : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact pois_shift2 r n
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left ((r : ℝ) ^ 2)


theorem pois_ge_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) P) :
    P {ω | 2 ≤ X ω} ≤ ENNReal.ofReal ((r : ℝ) ^ 2 / 2) := by
  have hmeas : MeasurableSet {x : ℝ | 2 ≤ x} := measurableSet_Ici
  rw [hX.measure_eq hmeas, Measure.map_apply (measurable_from_nat (f := fun k : ℕ => (k : ℝ)))
    hmeas]
  set f : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) / 2 with hf
  have hf0 : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [hf]; positivity
  have hs := (pois_fact2 r).div_const 2
  simp only [poissonMeasure_real_singleton] at hs
  have hint : Integrable f (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hs.summable.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n)]
    simp only [hf]
    ring
  have hval : ∫ n, f n ∂(poissonMeasure r) = (r : ℝ) ^ 2 / 2 := by
    rw [integral_poissonMeasure, ← hs.tsum_eq]
    congr 1; ext n; simp only [hf, smul_eq_mul]; ring
  calc (poissonMeasure r) ((fun k : ℕ => (k : ℝ)) ⁻¹' {x : ℝ | 2 ≤ x})
      = ∫⁻ n, ((fun k : ℕ => (k : ℝ)) ⁻¹' {x : ℝ | 2 ≤ x}).indicator 1 n ∂(poissonMeasure r) :=
        (lintegral_indicator_one (MeasurableSet.of_discrete)).symm
    _ ≤ ∫⁻ n, ENNReal.ofReal (f n) ∂(poissonMeasure r) := by
        refine lintegral_mono fun n => ?_
        by_cases hn : n ∈ (fun k : ℕ => (k : ℝ)) ⁻¹' {x : ℝ | 2 ≤ x}
        · rw [Set.indicator_of_mem hn, Pi.one_apply, ENNReal.one_le_ofReal]
          have h2 : (2 : ℝ) ≤ n := hn
          simp only [hf]; nlinarith
        · rw [Set.indicator_of_notMem hn]; exact bot_le
    _ = ENNReal.ofReal (∫ n, f n ∂(poissonMeasure r)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf0)).symm
    _ = ENNReal.ofReal ((r : ℝ) ^ 2 / 2) := by rw [hval]


/-- On `[0, T]`, a Poisson process has no jump of size `≥ 2`, almost surely. -/
theorem unit_T {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ≥0} {a : Ω → ℝ → ℝ}
    (ha : IsPoissonProcess P rate a) (T : ℝ) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ s, 0 < s → s ≤ T → ∃ v, 0 ≤ v ∧ v < s ∧ ∀ w ∈ Set.Ico v s, a ω s ≤ a ω w + 1 := by
  obtain ⟨-, hnat, hmono, -, -, hlaw⟩ := ha
  rw [ae_iff]
  set B := {ω | ¬ ∀ s, 0 < s → s ≤ T → ∃ v, 0 ≤ v ∧ v < s ∧
    ∀ w ∈ Set.Ico v s, a ω s ≤ a ω w + 1} with hB
  have hbound : ∀ m : ℕ, 0 < m →
      P B ≤ ENNReal.ofReal ((rate : ℝ) ^ 2 * T ^ 2 / (2 * m)) := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set h : ℝ := T / m with hh
    have hh0 : 0 < h := by positivity
    have hsub : B ⊆ ⋃ k ∈ Finset.range m, {ω | 2 ≤ a ω ((k + 1 : ℕ) * h) - a ω (k * h)} := by
      intro ω hω
      simp only [hB, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hω
      obtain ⟨s, hs, hsT, hbad⟩ := hω
      set K' := ⌈s / h⌉₊ with hK'
      have hK'1 : 1 ≤ K' := Nat.one_le_iff_ne_zero.2 (by
        rw [hK']; exact (Nat.ceil_pos.2 (by positivity)).ne')
      have hK'm : K' ≤ m := by
        rw [hK']
        refine Nat.ceil_le.2 ?_
        rw [div_le_iff₀ hh0, hh]
        field_simp
        exact hsT
      have hup : s ≤ (K' : ℝ) * h := by
        have := Nat.le_ceil (s / h)
        rw [← hK'] at this
        rwa [div_le_iff₀ hh0] at this
      have hlow : ((K' - 1 : ℕ) : ℝ) * h < s := by
        have := Nat.ceil_lt_add_one (show 0 ≤ s / h by positivity)
        rw [← hK'] at this
        have e : ((K' - 1 : ℕ) : ℝ) = (K' : ℝ) - 1 := by
          rw [Nat.cast_sub hK'1]; simp
        rw [e]
        have : (K' : ℝ) - 1 < s / h := by linarith
        rwa [lt_div_iff₀ hh0] at this
      have hv0 : (0 : ℝ) ≤ ((K' - 1 : ℕ) : ℝ) * h := by positivity
      obtain ⟨w, hw, hws⟩ := hbad _ hv0 hlow
      refine Set.mem_iUnion₂.2 ⟨K' - 1, Finset.mem_range.2 (by omega), ?_⟩
      have hw0 : 0 ≤ w := hv0.trans hw.1
      have e1 : ((K' - 1 + 1 : ℕ) : ℝ) = K' := by
        rw [Nat.sub_add_cancel hK'1]
      show 2 ≤ a ω ((K' - 1 + 1 : ℕ) * h) - a ω ((K' - 1 : ℕ) * h)
      rw [e1]
      have m1 := hmono ω (Set.mem_Ici.2 hv0) (Set.mem_Ici.2 hw0) hw.1
      have m2 := hmono ω (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 (hs.le.trans hup)) hup
      obtain ⟨kw, hkw⟩ := hnat ω w hw0
      obtain ⟨ks, hks⟩ := hnat ω s hs.le
      have hgap : (kw : ℝ) + 1 < ks := by rw [← hkw, ← hks]; linarith
      have hgap' : kw + 2 ≤ ks := by
        have : kw + 1 < ks := by exact_mod_cast hgap
        omega
      have : (kw : ℝ) + 2 ≤ ks := by exact_mod_cast hgap'
      rw [hkw] at m1
      rw [hks] at m2
      linarith
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hk : ∀ k ∈ Finset.range m, P {ω | 2 ≤ a ω ((k + 1 : ℕ) * h) - a ω (k * h)} ≤
        ENNReal.ofReal (((rate : ℝ) * h) ^ 2 / 2) := by
      intro k _
      have hk0 : (0 : ℝ) ≤ k * h := by positivity
      have hkk : (k : ℝ) * h ≤ (k + 1 : ℕ) * h := by push_cast; nlinarith
      have := pois_ge_two (hlaw _ _ hk0 hkk)
      have e : ((k + 1 : ℕ) : ℝ) * h - k * h = h := by push_cast; ring
      rw [e, NNReal.coe_mul, Real.coe_toNNReal _ hh0.le] at this
      exact this
    refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hh]
    field_simp
  have hT0 : Tendsto (fun m : ℕ => ENNReal.ofReal ((rate : ℝ) ^ 2 * T ^ 2 / (2 * ((m : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal 0)) := by
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((rate : ℝ) ^ 2 * T ^ 2 / 2)
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    field_simp
  rw [ENNReal.ofReal_zero] at hT0
  refine le_antisymm (ge_of_tendsto' hT0 fun m => ?_) bot_le
  have := hbound (m + 1) (Nat.succ_pos m)
  push_cast at this
  exact this

theorem countPath_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ≥0}
    {a : Ω → ℝ → ℝ} (ha : IsPoissonProcess P rate a) : ∀ᵐ ω ∂P, CountPath (a ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ s : ℝ, 0 < s → s ≤ ((T + 1 : ℕ) : ℝ) →
      ∃ v : ℝ, 0 ≤ v ∧ v < s ∧ ∀ w ∈ Set.Ico v s, a ω s ≤ a ω w + 1 :=
    ae_all_iff.2 fun T => unit_T ha _ (by positivity)
  filter_upwards [hall] with ω hω
  obtain ⟨h0, hnat, hmono, hrc, -, -⟩ := ha
  refine ⟨h0 ω, hnat ω, hmono ω, hrc ω, fun s hs => ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_ge s
  exact hω T s hs (hT.trans (by push_cast; linarith))


/-! ### The history filtration -/


theorem jump_limit' {N : ℕ} {a : ℝ → ℝ} (ha : CountPath a) (x : Fin N → ℝ → ℝ)
    (hcad : ∀ j, IsCadlag (x j)) (hnat : ∀ j w, 0 ≤ w → ∃ k : ℕ, x j w = k)
    (F : ℕ → (Fin N → ℝ) → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun m => ∑ j ∈ Finset.range (m + 1),
        ∑ k ∈ Finset.Ioc ⌊a (gridR s t m j)⌋₊ ⌊a (gridR s t m (j + 1))⌋₊,
          F k (fun l => x l (gridR s t m j))) atTop
      (𝓝 (∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊,
        F k (fun l => Function.leftLim (x l) (tau a k)))) := by
  have hg0 : ∀ m j, 0 ≤ gridR s t m j := fun m j => hs.trans (grid_ge hst.le m j)
  have hid : ∀ m, ∑ j ∈ Finset.range (m + 1),
      ∑ k ∈ Finset.Ioc ⌊a (gridR s t m j)⌋₊ ⌊a (gridR s t m (j + 1))⌋₊,
        F k (fun l => x l (gridR s t m j)) =
      ∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊, F k (fun l => x l (phiR s t m (tau a k))) := by
    intro m
    have hbm : Monotone (fun j => ⌊a (gridR s t m j)⌋₊) := fun j k hjk =>
      Nat.floor_le_floor (ha.mono (Set.mem_Ici.2 (hg0 m j)) (Set.mem_Ici.2 (hg0 m k))
        (grid_mono hst.le m hjk))
    have h := sum_Ioc_split (fun k => F k (fun l => x l (phiR s t m (tau a k))))
      (fun j => ⌊a (gridR s t m j)⌋₊) hbm (m + 1)
    simp only [grid_zero, grid_last] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := tau_between ha (hg0 m j) (grid_mono hst.le m (Nat.le_succ j)) hk
    rw [phi_grid hst m j h1 h2]
  simp_rw [hid]
  refine tendsto_finsetSum _ fun k hk => ?_
  have hv := (tau_between ha hs hst.le hk).1
  refine tendsto_const_nhds.congr' ?_
  have := (phi_tendsto hst hv).eventually (left_ev_tuple x hcad hnat (hs.trans_lt hv))
  exact this.mono fun m hm => by simp only at hm ⊢; rw [hm]

/-! ### The primitive σ-algebra -/

def primO {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
    MeasurableSpace.comap (fun ω (k : ℕ) => S.θ n (k + 1) ω) inferInstance

def pastA {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (s : ℝ≥0) :
    MeasurableSpace Ω :=
  ⨆ (v : ℝ≥0) (_ : v ≤ s), MeasurableSpace.comap (fun ω => S.A0 n ω v) inferInstance

def Gs {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (s : ℝ≥0) :
    MeasurableSpace Ω := primO S n ⊔ pastA S n s

theorem ioc_sum_meas : Measurable (fun p : (ℕ → ℝ) × (ℕ × ℕ) =>
    ∑ k ∈ Finset.Ioc p.2.1 p.2.2, p.1 k) :=
  measurable_from_prod_countable_left fun y => by
    show Measurable fun x : ℕ → ℝ => ∑ k ∈ Finset.Ioc y.1 y.2, x k
    exact Finset.measurable_sum _ fun k _ => measurable_pi_apply k

theorem AEM.ioc_sum {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {B1 B2 : Ω → ℕ} (hB1 : AEM m P B1) (hB2 : AEM m P B2) {h : ℕ → Ω → ℝ}
    (hh : ∀ k, 1 ≤ k → AEM m P (h k)) :
    AEM m P (fun ω => ∑ k ∈ Finset.Ioc (B1 ω) (B2 ω), h k ω) := by
  have hh' : ∀ k, AEM m P (fun ω => if 1 ≤ k then h k ω else 0) := by
    intro k
    by_cases hk : 1 ≤ k
    · simpa [hk] using hh k hk
    · simpa [hk] using AEM.const (m := m) (P := P) (0 : ℝ)
  have hT := (AEM.pi hh').prodMk (hB1.prodMk hB2)
  refine (hT.comp ioc_sum_meas).congr (Eventually.of_forall fun ω => ?_)
  refine Finset.sum_congr rfl fun k hk => ?_
  have : 1 ≤ k := by have := (Finset.mem_Ioc.1 hk).1; omega
  simp [this]

theorem rank_eq_meas (i : Fin N) : Measurable (fun p : (Fin N → ℝ) × Fin N =>
    if rank p.1 i = p.2 then (1 : ℝ) else 0) :=
  measurable_from_prod_countable_left fun r =>
    Measurable.ite ((meas_rank i) (measurableSet_singleton r)) measurable_const measurable_const

end Aux_RankBasedSDI_hr

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_qlr
open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_hr

variable {N : ℕ}

/-! ### Potential service as a natural number -/

/-- The potential service count `S(t)` as a natural number (`⊤ ↦ 0`, never used). -/
noncomputable def Shat (z : ℕ → ℝ) (t : ℝ) : ℕ := (potentialService z t).toNat

theorem ps_mono (z : ℕ → ℝ) {t t' : ℝ} (h : t ≤ t') :
    potentialService z t ≤ potentialService z t' :=
  iSup₂_le fun k hk => le_iSup₂_of_le
    (f := fun (k : ℕ) (_ : ∑ j ∈ Finset.range k, z j ≤ t') => (k : ℕ∞)) k (hk.trans h) le_rfl

theorem ps_ge (z : ℕ → ℝ) {t : ℝ} {k : ℕ} (h : ∑ j ∈ Finset.range k, z j ≤ t) :
    (k : ℕ∞) ≤ potentialService z t :=
  le_iSup₂_of_le (f := fun (k : ℕ) (_ : ∑ j ∈ Finset.range k, z j ≤ t) => (k : ℕ∞)) k h le_rfl

theorem ps_eq (z : ℕ → ℝ) {t : ℝ} (h : potentialService z t ≠ ⊤) :
    potentialService z t = (Shat z t : ℕ∞) :=
  (ENat.coe_toNat h).symm

theorem psum_mono {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j) {k l : ℕ} (h : k ≤ l) :
    ∑ j ∈ Finset.range k, z j ≤ ∑ j ∈ Finset.range l, z j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun j _ _ => hz j

theorem gap_pos {z : ℕ → ℝ} {t : ℝ} (h : potentialService z t ≠ ⊤) :
    t < ∑ j ∈ Finset.range (Shat z t + 1), z j := by
  by_contra hc
  push_neg at hc
  have := ps_ge z hc
  rw [ps_eq z h] at this
  norm_cast at this
  omega

theorem Shat_const {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j) {t t' : ℝ} (h : potentialService z t ≠ ⊤)
    (htt : t ≤ t') (ht' : t' < ∑ j ∈ Finset.range (Shat z t + 1), z j) :
    Shat z t' = Shat z t := by
  have hle : potentialService z t' ≤ (Shat z t : ℕ∞) := by
    refine iSup₂_le fun k hk => ?_
    by_contra hc
    push_neg at hc
    have hc' : Shat z t < k := by exact_mod_cast hc
    have := psum_mono hz (show Shat z t + 1 ≤ k by omega)
    linarith
  have hge : (Shat z t : ℕ∞) ≤ potentialService z t' := (ps_eq z h) ▸ ps_mono z htt
  have heq : potentialService z t' = Shat z t := le_antisymm hle hge
  show (potentialService z t').toNat = Shat z t
  rw [heq, ENat.toNat_coe]

theorem Shat_mono {z : ℕ → ℝ} {t t' : ℝ} (h : t ≤ t') (hfin : potentialService z t' ≠ ⊤) :
    Shat z t ≤ Shat z t' :=
  ENat.toNat_le_toNat (ps_mono z h) hfin

/-! ### Busy time and the Picard map -/

/-- The busy time `∫₀ᵘ 1{x(s) > 0} ds` of a queue-length path. -/
noncomputable def Tx (x : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, if 0 < x s then (1 : ℝ) else 0

/-- One Picard step of the queueing equations (2.1), (2.2), (2.5), (2.8). -/
noncomputable def Psi (x0 : Fin N → ℝ) (e : Fin N → ℝ → ℝ) (a : ℝ → ℝ) (θ : ℕ → Fin N)
    (z : Fin N → ℕ → ℝ) (x : Fin N → ℝ → ℝ) : Fin N → ℝ → ℝ :=
  fun i u => if u < 0 then 0 else
    max 0 (x0 i + e i u + routedCount x a θ i u - (Shat (z i) (Tx (x i) u) : ℝ))

/-- The Picard iterates, started from the zero path. -/
noncomputable def iter (x0 : Fin N → ℝ) (e : Fin N → ℝ → ℝ) (a : ℝ → ℝ) (θ : ℕ → Fin N)
    (z : Fin N → ℕ → ℝ) : ℕ → Fin N → ℝ → ℝ
  | 0 => fun _ _ => 0
  | m + 1 => Psi x0 e a θ z (iter x0 e a θ z m)

/-- Pathwise hypotheses: primitives and a solution of the queueing equations. -/
structure Good (x0 : Fin N → ℝ) (e : Fin N → ℝ → ℝ) (a : ℝ → ℝ) (θ : ℕ → Fin N)
    (z : Fin N → ℕ → ℝ) (X : Fin N → ℝ → ℝ) : Prop where
  ha : CountPath a
  e_cad : ∀ i, IsCadlag (e i)
  e_nat : ∀ i t, 0 ≤ t → ∃ k : ℕ, e i t = k
  x0_nat : ∀ i, ∃ k : ℕ, x0 i = k
  z_nonneg : ∀ i j, 0 ≤ z i j
  fin : ∀ i t, 0 ≤ t → potentialService (z i) t ≠ ⊤
  X_cad : ∀ i, IsCadlag (X i)
  X_nat : ∀ i t, 0 ≤ t → ∃ k : ℕ, X i t = k
  fix : ∀ i t, 0 ≤ t →
    X i t = x0 i + e i t + routedCount X a θ i t - (Shat (z i) (Tx (X i) t) : ℝ)

/-! ### Analytic helpers -/

theorem mono_leftlim {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    ∃ l, Tendsto f (𝓝[<] t) (𝓝 l) := by
  have hg : Monotone (fun u => f (max u 0)) := fun u v huv =>
    hf (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max huv le_rfl)
  refine ⟨_, (hg.tendsto_nhdsLT t).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  simp only [max_eq_left hu.1.le]

theorem countPath_cadlag {a : ℝ → ℝ} (ha : CountPath a) : IsCadlag a :=
  ⟨ha.rc, fun _ ht => mono_leftlim ha.mono ht⟩

theorem ae_meas_cadlag (x : ℝ → ℝ) (hcad : IsCadlag x) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, x w = k)
    (G : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    AEStronglyMeasurable (fun v => G (x v)) (volume.restrict (Set.Ioc s t)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun m v => G (x (phiR s t m v)))
    (fun m => (phi_meas s t m (fun v => G (x v))).aestronglyMeasurable) ?_
  have hJ := jump_countable x hcad hnat
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hJ.ae_notMem volume] with v hv hvI
  have hv0 : 0 < v := hs.trans_lt hvI.1
  have hev := (phi_tendsto hst hvI.1).eventually (left_ev x hcad hnat hv0)
  have hxv : Function.leftLim x v = x v := by
    by_contra h; exact hv ⟨hv0, h⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with m hm
  rw [hm, hxv]

theorem ii_cadlag_aux (x : ℝ → ℝ) (hcad : IsCadlag x) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, x w = k)
    (G : ℝ → ℝ) (hG : ∀ y, |G y| ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun v => G (x v)) volume s t := by
  rcases eq_or_lt_of_le hst with h | h
  · subst h; exact IntervalIntegrable.refl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc s t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  exact (integrable_const (1 : ℝ)).mono' (ae_meas_cadlag x hcad hnat G hs h)
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hG _)

theorem ii_cadlag (x : ℝ → ℝ) (hcad : IsCadlag x) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, x w = k)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun v => if 0 < x v then (1 : ℝ) else 0) volume s t := by
  have hG : ∀ y : ℝ, |(if 0 < y then (1 : ℝ) else 0)| ≤ 1 := fun y => by split_ifs <;> norm_num
  rcases le_total s t with hst | hts
  · exact ii_cadlag_aux x hcad hnat (fun y => if 0 < y then (1 : ℝ) else 0) hG hs hst
  · exact (ii_cadlag_aux x hcad hnat (fun y => if 0 < y then (1 : ℝ) else 0) hG ht hts).symm

theorem Tx_nonneg (x : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Tx x u :=
  intervalIntegral.integral_nonneg hu fun s _ => by split_ifs <;> norm_num

theorem Tx_congr {x y : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (h : ∀ s, 0 ≤ s → s < u → x s = y s) :
    Tx x u = Tx y u := by
  unfold Tx
  rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hu,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  simp only [h s hs.1.le hs.2]

theorem Tx_split {x : ℝ → ℝ}
    (hint : ∀ s t, 0 ≤ s → 0 ≤ t →
      IntervalIntegrable (fun v => if 0 < x v then (1 : ℝ) else 0) volume s t)
    {p u : ℝ} (hp : 0 ≤ p) (hpu : p ≤ u) :
    Tx x u = Tx x p + ∫ s in p..u, if 0 < x s then (1 : ℝ) else 0 :=
  (intervalIntegral.integral_add_adjacent_intervals (hint 0 p le_rfl hp)
    (hint p u hp (hp.trans hpu))).symm

theorem incr_bounds (x : ℝ → ℝ) {p u : ℝ} (hpu : p ≤ u) :
    0 ≤ (∫ s in p..u, if 0 < x s then (1 : ℝ) else 0) ∧
      (∫ s in p..u, if 0 < x s then (1 : ℝ) else 0) ≤ u - p := by
  constructor
  · exact intervalIntegral.integral_nonneg hpu fun s _ => by split_ifs <;> norm_num
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := u) (C := 1)
      (f := fun s => if 0 < x s then (1 : ℝ) else 0) (fun s _ => by split_ifs <;> norm_num)
    rw [abs_of_nonneg (sub_nonneg.2 hpu), one_mul, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this

theorem leftLim_congr {f g : ℝ → ℝ} {τ l : ℝ} (hg : Tendsto g (𝓝[<] τ) (𝓝 l))
    (h : f =ᶠ[𝓝[<] τ] g) : Function.leftLim f τ = Function.leftLim g τ := by
  rw [leftLim_eq_of_tendsto hg, leftLim_eq_of_tendsto (hg.congr' h.symm)]

theorem mem_Ioc_of_Icc {a : ℝ → ℝ} (ha : CountPath a) {u : ℝ} {k : ℕ}
    (hk : k ∈ Finset.Icc 1 ⌊a u⌋₊) : k ∈ Finset.Ioc ⌊a 0⌋₊ ⌊a u⌋₊ := by
  rw [ha.zero, Nat.floor_zero]
  rw [Finset.mem_Icc] at hk
  rw [Finset.mem_Ioc]
  omega

theorem rc_congr {a : ℝ → ℝ} (ha : CountPath a) (θ : ℕ → Fin N) (i : Fin N)
    {x X : Fin N → ℝ → ℝ} (hX : ∀ j, IsCadlag (X j)) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ j s, 0 ≤ s → s < u → x j s = X j s) :
    routedCount x a θ i u = routedCount X a θ i u := by
  unfold routedCount
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := tau_between ha le_rfl hu (mem_Ioc_of_Icc ha hk)
  have hL : (fun j => Function.leftLim (x j) (arrivalEpoch a k)) =
      fun j => Function.leftLim (X j) (arrivalEpoch a k) := by
    funext j
    obtain ⟨l, hl⟩ := (hX j).2 _ h1
    refine leftLim_congr (τ := tau a k) hl ?_
    filter_upwards [Ioo_mem_nhdsLT h1] with s hs
    exact h j s hs.1.le (lt_of_lt_of_le hs.2 h2)
  rw [hL]

variable {x0 : Fin N → ℝ} {e : Fin N → ℝ → ℝ} {a : ℝ → ℝ} {θ : ℕ → Fin N} {z : Fin N → ℕ → ℝ}
  {X : Fin N → ℝ → ℝ}

theorem Good.X_int (hG : Good x0 e a θ z X) (j : Fin N) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun v => if 0 < X j v then (1 : ℝ) else 0) volume s t :=
  ii_cadlag (X j) (hG.X_cad j) (hG.X_nat j) hs ht

theorem Psi_fix (hG : Good x0 e a θ z X) (i : Fin N) {u : ℝ} (hu : 0 ≤ u) :
    Psi x0 e a θ z X i u = X i u := by
  unfold Psi
  rw [if_neg (not_lt.2 hu), ← hG.fix i u hu]
  obtain ⟨k, hk⟩ := hG.X_nat i u hu
  rw [hk]; exact max_eq_right (Nat.cast_nonneg k)

/-- Causality: `Ψ(x)(u)` only depends on `x` on `[0, u)`. -/
theorem Psi_causal (hG : Good x0 e a θ z X) {x : Fin N → ℝ → ℝ} (i : Fin N) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ j s, 0 ≤ s → s < u → x j s = X j s) :
    Psi x0 e a θ z x i u = X i u := by
  rw [← Psi_fix hG i hu]
  unfold Psi
  rw [rc_congr hG.ha θ i hG.X_cad hu h, Tx_congr hu (h i)]

/-- The local step: agreement on `[0, p]` propagates over a stretch `[p, q)` on which the
primitives and the solution are constant and idle servers cannot complete a service. -/
theorem step_core (hG : Good x0 e a θ z X) {x : Fin N → ℝ → ℝ}
    (hxint : ∀ j s t, 0 ≤ s → 0 ≤ t →
      IntervalIntegrable (fun v => if 0 < x j v then (1 : ℝ) else 0) volume s t)
    {p q : ℝ} (hp : 0 ≤ p)
    (hx : ∀ j s, 0 ≤ s → s ≤ p → x j s = X j s)
    (hXc : ∀ j s, p ≤ s → s < q → X j s = X j p)
    (hec : ∀ j s, p ≤ s → s < q → e j s = e j p)
    (hac : ∀ s, p ≤ s → s < q → a s = a p)
    (hgap : ∀ j, X j p = 0 →
      q - p ≤ ∑ l ∈ Finset.range (Shat (z j) (Tx (X j) p) + 1), z j l - Tx (X j) p)
    (i : Fin N) {u : ℝ} (hpu : p ≤ u) (huq : u < q) : Psi x0 e a θ z x i u = X i u := by
  rcases eq_or_lt_of_le hpu with rfl | hpu'
  · exact Psi_causal hG i hp fun j s hs hsu => hx j s hs hsu.le
  have hu : 0 ≤ u := hp.trans hpu
  have hxlt : ∀ j s, 0 ≤ s → s < p → x j s = X j s := fun j s hs hsp => hx j s hs hsp.le
  have hRx : routedCount x a θ i u = routedCount X a θ i p := by
    have : routedCount x a θ i u = routedCount x a θ i p := by
      unfold routedCount; rw [hac u hpu huq]
    rw [this, rc_congr hG.ha θ i hG.X_cad hp hxlt]
  have hRX : routedCount X a θ i u = routedCount X a θ i p := by
    unfold routedCount; rw [hac u hpu huq]
  have hTp : Tx (x i) p = Tx (X i) p := Tx_congr hp (hxlt i)
  have hTx := Tx_split (hxint i) hp hpu
  obtain ⟨hb1, hb2⟩ := incr_bounds (x i) hpu
  have hD : Shat (z i) (Tx (x i) u) = Shat (z i) (Tx (X i) p) := by
    by_cases h0 : X i p = 0
    · refine Shat_const (hG.z_nonneg i) (hG.fin i _ (Tx_nonneg _ hp)) (by rw [hTx, hTp]; linarith)
        ?_
      have := hgap i h0
      rw [hTx, hTp]; linarith
    · have hpos : 0 < X i p := by
        obtain ⟨k, hk⟩ := hG.X_nat i p hp
        rw [hk] at h0 ⊢
        have : k ≠ 0 := fun hk0 => h0 (by rw [hk0]; simp)
        exact_mod_cast Nat.pos_of_ne_zero this
      have hTXu : Tx (X i) u = Tx (X i) p + (u - p) := by
        rw [Tx_split (fun s t hs ht => hG.X_int i hs ht) hp hpu]
        congr 1
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
        · simp
        · intro s hs
          rw [Set.uIcc_of_le hpu] at hs
          simp only [hXc i s hs.1 (lt_of_le_of_lt hs.2 huq), hpos, if_true]
      have hSeq : Shat (z i) (Tx (X i) u) = Shat (z i) (Tx (X i) p) := by
        have h1 := hG.fix i u hu
        have h2 := hG.fix i p hp
        rw [hXc i u hpu huq, hec i u hpu huq, hRX] at h1
        have : (Shat (z i) (Tx (X i) u) : ℝ) = Shat (z i) (Tx (X i) p) := by linarith
        exact_mod_cast this
      refine le_antisymm ?_ ?_
      · rw [← hSeq]
        exact Shat_mono (by rw [hTx, hTXu, hTp]; linarith) (hG.fin i _ (Tx_nonneg _ hu))
      · exact Shat_mono (by rw [hTx, hTp]; linarith) (hG.fin i _ (Tx_nonneg _ hu))
  unfold Psi
  rw [if_neg (not_lt.2 hu), hRx, hD, hec i u hpu huq, hXc i u hpu huq, ← hG.fix i p hp]
  obtain ⟨k, hk⟩ := hG.X_nat i p hp
  rw [hk]; exact max_eq_right (Nat.cast_nonneg k)

theorem ev_Ico {P : ℝ → Prop} {c : ℝ} (h : ∀ᶠ w in 𝓝[≥] c, P w) :
    ∀ᶠ q in 𝓝[>] c, ∀ s, c ≤ s → s < q → P s := by
  obtain ⟨q0, hq0, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hq0] with q hq s hcs hsq
  exact hsub ⟨hcs, hsq.trans hq.2⟩

/-- The right step at `c`. -/
theorem right_step (hG : Good x0 e a θ z X) {c : ℝ} (hc : 0 ≤ c) :
    ∃ q, c < q ∧ ∀ x : Fin N → ℝ → ℝ, (∀ j s t, 0 ≤ s → 0 ≤ t →
      IntervalIntegrable (fun v => if 0 < x j v then (1 : ℝ) else 0) volume s t) →
      (∀ j s, 0 ≤ s → s ≤ c → x j s = X j s) →
      ∀ i u, 0 ≤ u → u < q → Psi x0 e a θ z x i u = X i u := by
  have hC1 : ∀ᶠ q in 𝓝[>] c, ∀ s, c ≤ s → s < q → ∀ j, X j s = X j c :=
    ev_Ico (eventually_all.2 fun j => right_const (X j) (hG.X_cad j) (hG.X_nat j) hc)
  have hC2 : ∀ᶠ q in 𝓝[>] c, ∀ s, c ≤ s → s < q → ∀ j, e j s = e j c :=
    ev_Ico (eventually_all.2 fun j => right_const (e j) (hG.e_cad j) (hG.e_nat j) hc)
  have hC3 : ∀ᶠ q in 𝓝[>] c, ∀ s, c ≤ s → s < q → a s = a c :=
    ev_Ico (right_const a (countPath_cadlag hG.ha) hG.ha.nat hc)
  have hC4 : ∀ᶠ q in 𝓝[>] c, ∀ j, X j c = 0 →
      q - c ≤ ∑ l ∈ Finset.range (Shat (z j) (Tx (X j) c) + 1), z j l - Tx (X j) c := by
    refine eventually_all.2 fun j => ?_
    have hg := gap_pos (hG.fin j _ (Tx_nonneg (X j) hc))
    have hgp : 0 < ∑ l ∈ Finset.range (Shat (z j) (Tx (X j) c) + 1), z j l - Tx (X j) c := by
      linarith
    have : ∀ᶠ q in 𝓝 c, q < c + (∑ l ∈ Finset.range (Shat (z j) (Tx (X j) c) + 1), z j l -
        Tx (X j) c) := gt_mem_nhds (lt_add_of_pos_right c hgp)
    filter_upwards [nhdsWithin_le_nhds this] with q hq _
    linarith
  obtain ⟨q, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hcq⟩ :=
    (((hC1.and hC2).and hC3).and hC4).and (self_mem_nhdsWithin : ∀ᶠ q in 𝓝[>] c, c < q) |>.exists
  refine ⟨q, hcq, fun x hxint hx i u hu huq => ?_⟩
  rcases le_or_gt c u with hcu | huc
  · exact step_core hG hxint hc hx (fun j s h h' => h1 s h h' j) (fun j s h h' => h2 s h h' j)
      h3 h4 i hcu huq
  · exact Psi_causal hG i hu fun j s hs hsu => hx j s hs (hsu.trans huc).le

/-- The left step at `c > 0`. -/
theorem left_step (hG : Good x0 e a θ z X) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ p in 𝓝[<] c, ∀ x : Fin N → ℝ → ℝ, (∀ j s t, 0 ≤ s → 0 ≤ t →
      IntervalIntegrable (fun v => if 0 < x j v then (1 : ℝ) else 0) volume s t) →
      (∀ j s, 0 ≤ s → s ≤ p → x j s = X j s) →
      ∀ i u, 0 ≤ u → u < c → Psi x0 e a θ z x i u = X i u := by
  have hP : ∀ᶠ s in 𝓝[<] c, (∀ j, X j s = Function.leftLim (X j) c) ∧
      (∀ j, e j s = Function.leftLim (e j) c) ∧ a s = Function.leftLim a c ∧ 0 < s :=
    (eventually_all.2 fun j => left_ev (X j) (hG.X_cad j) (hG.X_nat j) hc).and
      ((eventually_all.2 fun j => left_ev (e j) (hG.e_cad j) (hG.e_nat j) hc).and
        ((left_ev a (countPath_cadlag hG.ha) hG.ha.nat hc).and
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hc) fun u hu => hu.1)))
  obtain ⟨lo, hlo, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hP
  have hlo' : lo < c := hlo
  set m0 := (lo + c) / 2 with hm0
  have hm0I : m0 ∈ Set.Ioo lo c := ⟨by rw [hm0]; linarith, by rw [hm0]; linarith⟩
  have hm0p : 0 < m0 := (hsub hm0I).2.2.2
  -- busy time is constant on idle stretches inside `(lo, c)`
  have hTconst : ∀ j s1 s2, s1 ∈ Set.Ioo lo c → s2 ∈ Set.Ioo lo c → s1 ≤ s2 → X j s1 = 0 →
      Tx (X j) s2 = Tx (X j) s1 := by
    intro j s1 s2 h1 h2 h12 h0
    have hs1 : 0 < s1 := (hsub h1).2.2.2
    rw [Tx_split (fun s t hs ht => hG.X_int j hs ht) hs1.le h12]
    have : (∫ s in s1..s2, if 0 < X j s then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
      · simp
      · intro s hs
        rw [Set.uIcc_of_le h12] at hs
        have hsI : s ∈ Set.Ioo lo c := ⟨lt_of_lt_of_le h1.1 hs.1, lt_of_le_of_lt hs.2 h2.2⟩
        have : X j s = 0 := by rw [(hsub hsI).1 j, ← (hsub h1).1 j, h0]
        simp [this]
    rw [this, add_zero]
  have hgap : ∀ᶠ p in 𝓝[<] c, p ∈ Set.Ioo lo c ∧ ∀ j, X j m0 = 0 →
      c - p ≤ ∑ l ∈ Finset.range (Shat (z j) (Tx (X j) m0) + 1), z j l - Tx (X j) m0 := by
    refine (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlo') fun p hp => hp).and
      (eventually_all.2 fun j => ?_)
    have hg := gap_pos (hG.fin j _ (Tx_nonneg (X j) hm0p.le))
    filter_upwards [Ioo_mem_nhdsLT (show c - (∑ l ∈ Finset.range (Shat (z j) (Tx (X j) m0) + 1),
        z j l - Tx (X j) m0) < c by linarith)] with p hp _
    linarith [hp.1]
  filter_upwards [hgap] with p ⟨hpI, hpg⟩ x hxint hx i u hu huc
  have hp0 : 0 < p := (hsub hpI).2.2.2
  have hXc : ∀ j s, p ≤ s → s < c → X j s = X j p := fun j s h1 h2 => by
    have hsI : s ∈ Set.Ioo lo c := ⟨lt_of_lt_of_le hpI.1 h1, h2⟩
    rw [(hsub hsI).1 j, (hsub hpI).1 j]
  have hec : ∀ j s, p ≤ s → s < c → e j s = e j p := fun j s h1 h2 => by
    have hsI : s ∈ Set.Ioo lo c := ⟨lt_of_lt_of_le hpI.1 h1, h2⟩
    rw [(hsub hsI).2.1 j, (hsub hpI).2.1 j]
  have hac : ∀ s, p ≤ s → s < c → a s = a p := fun s h1 h2 => by
    have hsI : s ∈ Set.Ioo lo c := ⟨lt_of_lt_of_le hpI.1 h1, h2⟩
    rw [(hsub hsI).2.2.1, (hsub hpI).2.2.1]
  have hgp : ∀ j, X j p = 0 →
      c - p ≤ ∑ l ∈ Finset.range (Shat (z j) (Tx (X j) p) + 1), z j l - Tx (X j) p := by
    intro j h0
    have hm : X j m0 = 0 := by rw [(hsub hm0I).1 j, ← (hsub hpI).1 j, h0]
    have hT : Tx (X j) p = Tx (X j) m0 := by
      rcases le_total p m0 with h | h
      · exact (hTconst j p m0 hpI hm0I h h0).symm
      · exact hTconst j m0 p hm0I hpI h hm
    rw [hT]; exact hpg j hm
  rcases le_or_gt p u with hpu | hup
  · exact step_core hG hxint hp0.le hx hXc hec hac hgp i hpu huc
  · exact Psi_causal hG i hu fun j s hs hsu => hx j s hs (hsu.trans hup).le

/-- Agreement of the `m`-th iterate with the solution on `[0, c]`. -/
def Agree (x X : Fin N → ℝ → ℝ) (c : ℝ) : Prop := ∀ j s, 0 ≤ s → s ≤ c → x j s = X j s

/-- **Convergence of the Picard iterates**: they agree with the solution on `[0, v]` after
finitely many steps. -/
theorem iter_agree (hG : Good x0 e a θ z X)
    (hint : ∀ m j s t, 0 ≤ s → 0 ≤ t →
      IntervalIntegrable (fun v => if 0 < iter x0 e a θ z m j v then (1 : ℝ) else 0) volume s t)
    {v : ℝ} (hv : 0 ≤ v) : ∃ m, Agree (iter x0 e a θ z m) X v := by
  have hmono : ∀ m c, Agree (iter x0 e a θ z m) X c → Agree (iter x0 e a θ z (m + 1)) X c :=
    fun m c h j s hs hsc => Psi_causal hG j hs fun l w hw hws => h l w hw (hws.le.trans hsc)
  set A : Set ℝ := {c | 0 ≤ c ∧ c ≤ v ∧ ∃ m, Agree (iter x0 e a θ z m) X c} with hA
  have h0A : (0 : ℝ) ∈ A := ⟨le_rfl, hv, 1, fun j s hs hs0 => by
    have : s = 0 := le_antisymm hs0 hs
    subst this
    exact Psi_causal hG j le_rfl fun l w hw hw0 => absurd hw0 (not_lt.2 hw)⟩
  have hbdd : BddAbove A := ⟨v, fun c hc => hc.2.1⟩
  set c := sSup A with hc
  have hc0 : 0 ≤ c := le_csSup hbdd h0A
  have hcv : c ≤ v := csSup_le ⟨0, h0A⟩ fun c hc => hc.2.1
  have hcA : ∃ m, Agree (iter x0 e a θ z m) X c := by
    rcases eq_or_lt_of_le hc0 with h | hpos
    · rw [← h]; exact h0A.2.2
    · obtain ⟨lo, hlo, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (left_step hG hpos)
      obtain ⟨b, hbA, hlob⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ (show lo < c from hlo)
      have hbc : b ≤ c := le_csSup hbdd hbA
      obtain ⟨-, -, m, hm⟩ := hbA
      rcases eq_or_lt_of_le hbc with hbc' | hbc'
      · exact ⟨m, hbc' ▸ hm⟩
      · have hstep := hsub ⟨hlob, hbc'⟩ (iter x0 e a θ z m) (hint m) hm
        refine ⟨m + 2, fun j s hs hsc => Psi_causal hG j hs fun l w hw hws => ?_⟩
        exact hstep l w hw (lt_of_lt_of_le hws hsc)
  obtain ⟨m, hm⟩ := hcA
  rcases eq_or_lt_of_le hcv with hcv' | hcv'
  · exact ⟨m, hcv' ▸ hm⟩
  · exfalso
    obtain ⟨q, hcq, hq⟩ := right_step hG hc0
    set c' := min ((c + q) / 2) v with hc'
    have hc'A : c' ∈ A := by
      refine ⟨hc0.trans (le_min (by linarith) hcv), min_le_right _ _, m + 1, ?_⟩
      intro j s hs hsc
      exact hq _ (hint m) hm j s hs (lt_of_le_of_lt hsc
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    have : c' ≤ c := le_csSup hbdd hc'A
    have : c < c' := lt_min (by linarith) hcv'
    linarith


/-! ### Regularity of the iterates -/

theorem rc_right (ha : CountPath a) (x : Fin N → ℝ → ℝ) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ w in 𝓝[≥] t, routedCount x a θ i w = routedCount x a θ i t := by
  filter_upwards [right_const a (countPath_cadlag ha) ha.nat ht] with w hw
  unfold routedCount; rw [hw]

theorem rc_left (ha : CountPath a) (x : Fin N → ℝ → ℝ) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    ∃ l, Tendsto (fun w => routedCount x a θ i w) (𝓝[<] t) (𝓝 l) := by
  refine ⟨∑ k ∈ Finset.Icc 1 ⌊Function.leftLim a t⌋₊,
    (if rank (fun j => Function.leftLim (x j) (arrivalEpoch a k)) i = θ k then 1 else 0),
    tendsto_const_nhds.congr' ?_⟩
  filter_upwards [left_ev a (countPath_cadlag ha) ha.nat ht] with w hw
  unfold routedCount; rw [hw]

theorem rc_nat (x : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    ∃ k : ℕ, routedCount x a θ i t = k :=
  ⟨_, by unfold routedCount; rw [Finset.sum_boole]⟩

theorem natmax (p q : ℕ) : max 0 ((p : ℝ) - q) = ((p - q : ℕ) : ℝ) := by
  rcases le_total q p with h | h
  · rw [Nat.cast_sub h]; exact max_eq_right (sub_nonneg.2 (by exact_mod_cast h))
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact max_eq_left (sub_nonpos.2 (by exact_mod_cast h))

theorem Psi_reg (hG : Good x0 e a θ z X) {x : Fin N → ℝ → ℝ} (hx : ∀ j, IsCadlag (x j))
    (hxn : ∀ j t, 0 ≤ t → ∃ k : ℕ, x j t = k) (i : Fin N) :
    IsCadlag (Psi x0 e a θ z x i) ∧ ∀ t, 0 ≤ t → ∃ k : ℕ, Psi x0 e a θ z x i t = k := by
  have hint : ∀ s t, 0 ≤ s → 0 ≤ t →
      IntervalIntegrable (fun v => if 0 < x i v then (1 : ℝ) else 0) volume s t :=
    fun s t hs ht => ii_cadlag (x i) (hx i) (hxn i) hs ht
  have hTmono : ∀ u u', 0 ≤ u → u ≤ u' → Tx (x i) u ≤ Tx (x i) u' := fun u u' hu huu => by
    rw [Tx_split hint hu huu]; linarith [(incr_bounds (x i) huu).1]
  -- the departure term
  have hShr : ∀ t, 0 ≤ t → ∀ᶠ w in 𝓝[≥] t, Shat (z i) (Tx (x i) w) = Shat (z i) (Tx (x i) t) := by
    intro t ht
    have hg := gap_pos (hG.fin i _ (Tx_nonneg (x i) ht))
    filter_upwards [Ico_mem_nhdsGE (show t < t + (∑ l ∈ Finset.range
        (Shat (z i) (Tx (x i) t) + 1), z i l - Tx (x i) t) by linarith)] with w hw
    rw [Tx_split hint ht hw.1]
    obtain ⟨hb1, hb2⟩ := incr_bounds (x i) hw.1
    refine Shat_const (hG.z_nonneg i) (hG.fin i _ (Tx_nonneg (x i) ht)) (by linarith) ?_
    linarith [hw.2]
  have hShmono : MonotoneOn (fun u => (Shat (z i) (Tx (x i) u) : ℝ)) (Set.Ici 0) :=
    fun u hu u' hu' huu => by
      dsimp only
      exact_mod_cast Shat_mono (hTmono u u' hu huu)
        (hG.fin i _ (Tx_nonneg (x i) (le_trans (Set.mem_Ici.1 hu) huu)))
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · have hE := (hG.e_cad i).1 t ht
    have hR : ContinuousWithinAt (fun w => routedCount x a θ i w) (Set.Ici t) t :=
      tendsto_const_nhds.congr' (by
        filter_upwards [rc_right (θ := θ) hG.ha x i ht] with w hw; exact hw.symm)
    have hSh : ContinuousWithinAt (fun w => (Shat (z i) (Tx (x i) w) : ℝ)) (Set.Ici t) t :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hShr t ht] with w hw; rw [hw])
    have hsum : ContinuousWithinAt (fun w => max 0 (x0 i + e i w + routedCount x a θ i w -
        (Shat (z i) (Tx (x i) w) : ℝ))) (Set.Ici t) t :=
      (continuousWithinAt_const (b := (0 : ℝ))).max
        ((((continuousWithinAt_const (b := x0 i)).add hE).add hR).sub hSh)
    refine hsum.congr (fun y hy => ?_) ?_
    · show (if y < 0 then 0 else _) = _
      rw [if_neg (not_lt.2 (ht.trans hy))]
    · show (if t < 0 then 0 else _) = _
      rw [if_neg (not_lt.2 ht)]
  · obtain ⟨lE, hE⟩ := (hG.e_cad i).2 t ht
    obtain ⟨lR, hR⟩ := rc_left (θ := θ) hG.ha x i ht
    obtain ⟨lS, hS⟩ := mono_leftlim hShmono ht
    refine ⟨_, (tendsto_const_nhds.max
      (((tendsto_const_nhds (x := x0 i)).add hE |>.add hR).sub hS) : Tendsto
        (fun w => max 0 (x0 i + e i w + routedCount x a θ i w - (Shat (z i) (Tx (x i) w) : ℝ)))
        _ _).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht] with w hw
    show _ = (if w < 0 then 0 else _)
    rw [if_neg (not_lt.2 hw.1.le)]
  · obtain ⟨n1, h1⟩ := hG.x0_nat i
    obtain ⟨n2, h2⟩ := hG.e_nat i t ht
    obtain ⟨n3, h3⟩ := rc_nat (a := a) (θ := θ) x i t
    refine ⟨n1 + n2 + n3 - Shat (z i) (Tx (x i) t), ?_⟩
    show (if t < 0 then 0 else _) = _
    rw [if_neg (not_lt.2 ht), h1, h2, h3, ← natmax]
    push_cast; ring_nf

theorem iter_reg (hG : Good x0 e a θ z X) (m : ℕ) :
    (∀ j, IsCadlag (iter x0 e a θ z m j)) ∧ ∀ j t, 0 ≤ t → ∃ k : ℕ, iter x0 e a θ z m j t = k := by
  induction m with
  | zero =>
    refine ⟨fun j => ⟨fun t _ => continuousWithinAt_const, fun t _ => ⟨0, tendsto_const_nhds⟩⟩,
      fun j t _ => ⟨0, by simp [iter]⟩⟩
  | succ m ih =>
    exact ⟨fun j => (Psi_reg hG ih.1 ih.2 j).1, fun j => (Psi_reg hG ih.1 ih.2 j).2⟩

theorem iter_agree' (hG : Good x0 e a θ z X) {v : ℝ} (hv : 0 ≤ v) :
    ∃ m, Agree (iter x0 e a θ z m) X v :=
  iter_agree hG (fun m j s t hs ht => ii_cadlag _ ((iter_reg hG m).1 j) ((iter_reg hG m).2 j) hs ht) hv

/-! ### Measurability of the potential service count -/

theorem ps_le_meas (n : ℕ) :
    MeasurableSet {p : (ℕ → ℝ) × ℝ | potentialService p.1 p.2 ≤ n} := by
  have : {p : (ℕ → ℝ) × ℝ | potentialService p.1 p.2 ≤ n} =
      ⋂ k : ℕ, {p | ∑ j ∈ Finset.range k, p.1 j ≤ p.2 → k ≤ n} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter, potentialService, iSup₂_le_iff, Nat.cast_le]
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hk : k ≤ n
  · simp [hk]
  · simp only [hk, imp_false]
    exact (measurableSet_le (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp
      measurable_fst) measurable_snd).compl

theorem Shat_meas_nat : Measurable (fun p : (ℕ → ℝ) × ℝ => Shat p.1 p.2) := by
  refine measurable_to_countable' fun n => ?_
  rcases n with _ | m
  · have : (fun p : (ℕ → ℝ) × ℝ => Shat p.1 p.2) ⁻¹' {0} =
        {p | potentialService p.1 p.2 ≤ (0 : ℕ)} ∪
          ⋂ m : ℕ, {p | potentialService p.1 p.2 ≤ m}ᶜ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Shat, ENat.toNat_eq_zero, Set.mem_union,
        Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
      generalize potentialService p.1 p.2 = e
      induction e using ENat.recTopCoe with
      | top => simp
      | coe k =>
        constructor
        · rintro (h | h)
          · left; rw [h]; simp
          · exact absurd h (ENat.coe_ne_top k)
        · rintro (h | h)
          · left; exact_mod_cast Nat.le_zero.1 (by exact_mod_cast h)
          · exact absurd le_rfl (h k)
    rw [this]
    exact (ps_le_meas 0).union (MeasurableSet.iInter fun m => (ps_le_meas m).compl)
  · have : (fun p : (ℕ → ℝ) × ℝ => Shat p.1 p.2) ⁻¹' {m + 1} =
        {p | potentialService p.1 p.2 ≤ (m + 1 : ℕ)} \ {p | potentialService p.1 p.2 ≤ m} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Shat, Set.mem_diff, Set.mem_setOf_eq]
      rw [ENat.toNat_eq_iff (Nat.succ_ne_zero m)]
      generalize potentialService p.1 p.2 = e
      induction e using ENat.recTopCoe with
      | top =>
        constructor
        · intro h; exact absurd h.symm (by exact_mod_cast ENat.natCast_ne_top (m + 1))
        · intro h; exact absurd (top_le_iff.1 h.1) (by exact_mod_cast ENat.natCast_ne_top (m + 1))
      | coe k =>
        simp only [Nat.cast_inj, Nat.cast_le]
        omega
    rw [this]
    exact (ps_le_meas (m + 1)).diff (ps_le_meas m)

theorem Shat_meas : Measurable (fun p : (ℕ → ℝ) × ℝ => (Shat p.1 p.2 : ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp Shat_meas_nat

end Aux_RankBasedSDI_qlr

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_qlr
open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_hr

variable {N : ℕ}

theorem agree_mono {x0 : Fin N → ℝ} {e : Fin N → ℝ → ℝ} {a : ℝ → ℝ} {θ : ℕ → Fin N}
    {z : Fin N → ℕ → ℝ} {X : Fin N → ℝ → ℝ} (hG : Good x0 e a θ z X) {m m' : ℕ} (hmm : m ≤ m')
    {c : ℝ} (h : Agree (iter x0 e a θ z m) X c) : Agree (iter x0 e a θ z m') X c := by
  induction m', hmm using Nat.le_induction with
  | base => exact h
  | succ m' _ ih =>
    exact fun j s hs hsc => Psi_causal hG j hs fun l w hw hws => ih l w hw (hws.le.trans hsc)

/-- The σ-algebra of the primitives up to time `v`, with routing marks `θ_1, …, θ_{k-1}`. -/
def Rk {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (v : ℝ≥0)
    (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
    (⨆ (u : ℝ≥0) (_ : u ≤ v), MeasurableSpace.comap (fun ω => S.A0 n ω u) inferInstance) ⊔
    (⨆ (j : ℕ) (_ : j + 1 < k), MeasurableSpace.comap (S.θ n (j + 1)) inferInstance)

/-- The Picard iterates built from the primitives of `ω`. -/
noncomputable def itw {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n m : ℕ)
    (ω : Ω) : Fin N → ℝ → ℝ :=
  iter (fun i => (S.X0m n i ω : ℝ)) (fun i => S.E n i ω) (S.A0 n ω) (fun j => S.θ n j ω)
    (fun i j => S.Z n i j ω) m

theorem good_ae {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) :
    ∀ᵐ ω ∂S.P, Good (fun i => (S.X0m n i ω : ℝ)) (fun i => S.E n i ω) (S.A0 n ω)
      (fun j => S.θ n j ω) (fun i j => S.Z n i j ω) (fun i => S.X n i ω) := by
  have hZ : ∀ i j, ∀ᵐ ω ∂S.P, 0 ≤ S.Z n i (j + 1) ω := by
    intro i j
    have h0 : S.P {ω | S.Z n i (j + 1) ω < 0} = 0 := by
      have : S.P {ω | S.Z n i (j + 1) ω < 0} = (S.P.map (S.Z n i (j + 1))) (Set.Iio 0) := by
        rw [Measure.map_apply (S.Z_measurable n i (j + 1)) measurableSet_Iio]; rfl
      rw [this, (S.Z_law n i j).map_eq,
        Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => x / S.mu n i)) measurableSet_Iio]
      have hpre : (fun x : ℝ => x / S.mu n i) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
        ext x; simp [div_lt_iff₀ (S.mu_pos n i)]
      rw [hpre]; exact S.Φser_nonneg i
    rw [ae_iff]
    simpa using h0
  filter_upwards [countPath_ae (S.A0_poisson n), ae_all_iff.2 fun i => ae_all_iff.2 (hZ i),
    ae_all_iff.2 fun i => S.service n i, ae_all_iff.2 fun i => S.balance n i,
    ae_all_iff.2 fun i => S.busy n i, ae_all_iff.2 fun i => S.departures n i,
    ae_all_iff.2 fun i => S.routing n i] with ω hA0 hZω hserv hbal hbusy hdep hrout
  refine ⟨hA0, fun i => ⟨(S.E_poisson n i).2.2.2.1 ω,
    fun t ht => mono_leftlim ((S.E_poisson n i).2.2.1 ω) ht⟩,
    fun i t ht => (S.E_poisson n i).2.1 ω t ht, fun i => ⟨_, rfl⟩, fun i j => ?_,
    fun i t ht => ?_, fun i => S.X_cadlag n i ω, fun i t ht => S.X_nat n i ω t ht,
    fun i t ht => ?_⟩
  · rcases j with _ | j
    · rcases S.initial n i ω with h | h
      · exact h.2.ge
      · exact h.2.le
    · exact hZω i j
  · obtain ⟨k, -, hk⟩ := hserv i t ht
    show potentialService (fun j => S.Z n i j ω) t ≠ ⊤
    rw [hk]; exact ENat.natCast_ne_top k
  · have hT : S.T n i ω t = Tx (S.X n i ω) t := hbusy i t ht
    have hT0 : 0 ≤ S.T n i ω t := hT ▸ Tx_nonneg _ ht
    obtain ⟨k, hSk, hk⟩ := hserv i _ hT0
    have hSh : (Shat (fun j => S.Z n i j ω) (S.T n i ω t) : ℝ) = k := by
      unfold Shat; rw [hk, ENat.toNat_natCast]
    show S.X n i ω t = (S.X0m n i ω : ℝ) + S.E n i ω t +
      routedCount (fun i => S.X n i ω) (S.A0 n ω) (fun j => S.θ n j ω) i t -
      (Shat (fun j => S.Z n i j ω) (Tx (S.X n i ω) t) : ℝ)
    rw [hbal i t ht, ← hrout i t ht, hdep i t ht, ← hT, hSh, hSk]

end Aux_RankBasedSDI_qlr

open Aux_RankBasedSDI_qlr Aux_RankBasedSDI_hr RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (v : ℝ≥0) (k : ℕ) :
    ∃ Y : Ω → ℝ, Measurable[
        MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
        (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
        (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
        (⨆ (u : ℝ≥0) (_ : u ≤ v), MeasurableSpace.comap (fun ω => S.A0 n ω u) inferInstance) ⊔
        (⨆ (j : ℕ) (_ : j + 1 < k), MeasurableSpace.comap (S.θ n (j + 1)) inferInstance)] Y ∧
      ∀ᵐ ω ∂S.P, ⌊S.A0 n ω v⌋₊ < k → S.X n i ω v = Y ω := by
  -- measurability of the primitives with respect to `Rk`
  have hinitR : Measurable[Rk S n v k]
      (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) :=
    (comap_measurable _).mono (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left
      le_sup_left))) le_rfl
  have hx0R : ∀ i, Measurable[Rk S n v k] (fun ω => (S.X0m n i ω : ℝ)) := fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp hinitR)
  have hzR : ∀ i, Measurable[Rk S n v k] (fun ω j => S.Z n i j ω) := by
    intro i
    refine meas_pi_aux (m := Rk S n v k) fun j => ?_
    rcases j with _ | j
    · exact measurable_snd.comp ((measurable_pi_apply i).comp hinitR)
    · have hle : MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance ≤
          Rk S n v k := by
        unfold Rk
        exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right (le_iSup
          (fun i : Fin N => MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω)
            inferInstance) i)))
      exact (measurable_pi_apply j).comp ((comap_measurable
        (fun ω (k : ℕ) => S.Z n i (k + 1) ω)).mono hle le_rfl)
  have hER : ∀ i (u : ℝ), Measurable[Rk S n v k] (fun ω => S.E n i ω u) := fun i u =>
    (measurable_pi_apply u).comp ((comap_measurable (S.E n i)).mono
      (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right
        (le_iSup (fun i : Fin N => MeasurableSpace.comap (S.E n i) inferInstance) i))))) le_rfl)
  have hA0R : ∀ u : ℝ, 0 ≤ u → u ≤ v → Measurable[Rk S n v k] (fun ω => S.A0 n ω u) := by
    intro u hu huv
    have hle : MeasurableSpace.comap (fun ω => S.A0 n ω ((⟨u, hu⟩ : ℝ≥0) : ℝ)) inferInstance ≤
        Rk S n v k := by
      unfold Rk
      exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le
        (f := fun (w : ℝ≥0) (_ : w ≤ v) =>
        MeasurableSpace.comap (fun ω => S.A0 n ω w) inferInstance) ⟨u, hu⟩
          (show (⟨u, hu⟩ : ℝ≥0) ≤ v from huv) le_rfl))
    exact (comap_measurable (fun ω => S.A0 n ω ((⟨u, hu⟩ : ℝ≥0) : ℝ))).mono hle le_rfl
  have hθR : ∀ j, 1 ≤ j → j < k → Measurable[Rk S n v k] (S.θ n j) := by
    intro j hj1 hjk
    have hj' : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rw [← hj']
    exact (comap_measurable (S.θ n (j - 1 + 1))).mono (le_sup_of_le_right
      (le_iSup₂_of_le (f := fun (j : ℕ) (_ : j + 1 < k) =>
        MeasurableSpace.comap (S.θ n (j + 1)) inferInstance) (j - 1) (by omega) le_rfl)) le_rfl
  have hEv : MeasurableSet {ω | ⌊S.A0 n ω v⌋₊ < k} :=
    measurableSet_lt (Nat.measurable_floor.comp (S.A0_measurable n v)) measurable_const
  set P' := S.P.restrict {ω | ⌊S.A0 n ω v⌋₊ < k} with hP'
  have hgood := good_ae S n
  have hgood' := ae_restrict_of_ae (s := {ω | ⌊S.A0 n ω v⌋₊ < k}) hgood
  have hmonoA : ∀ ω (u : ℝ), 0 ≤ u → u ≤ v → ⌊S.A0 n ω u⌋₊ ≤ ⌊S.A0 n ω v⌋₊ := fun ω u hu huv =>
    Nat.floor_le_floor ((S.A0_poisson n).2.2.1 ω (Set.mem_Ici.2 hu) (Set.mem_Ici.2 v.2) huv)
  have hShR : ∀ i (T : Ω → ℝ), AEM (Rk S n v k) P' T →
      AEM (Rk S n v k) P' (fun ω => (Shat (fun j => S.Z n i j ω) (T ω) : ℝ)) := fun i T hT =>
    ((AEM.of_meas _ (hzR i)).prodMk hT).comp Shat_meas
  have hmax : Measurable (fun y : ℝ => max 0 y) := measurable_const.max measurable_id
  -- the iterates
  have hIt : ∀ m (u : ℝ), 0 ≤ u → u ≤ v → ∀ i,
      AEM (Rk S n v k) P' (fun ω => itw S n m ω i u) := by
    intro m
    induction m with
    | zero => intro u _ _ i; exact (AEM.const (0 : ℝ)).congr (Eventually.of_forall fun ω => rfl)
    | succ m ih =>
      intro u hu huv i
      rcases eq_or_lt_of_le hu with h0 | hpos
      · subst h0
        refine ((((AEM.of_meas _ (hx0R i)).add (AEM.of_meas _ (hER i 0))).sub
          (hShR i (fun _ => 0) (AEM.const 0))).comp hmax).congr
          (Eventually.of_forall fun ω => ?_)
        show (if (0 : ℝ) < 0 then 0 else _) = _
        rw [if_neg (lt_irrefl 0)]
        have h1 : ∀ x : Fin N → ℝ → ℝ,
            routedCount x (S.A0 n ω) (fun j => S.θ n j ω) i 0 = 0 := fun x => by
          unfold routedCount; simp [(S.A0_poisson n).1 ω]
        have h2 : ∀ f : ℝ → ℝ, Tx f 0 = 0 := fun f => by unfold Tx; simp
        rw [h1, h2, add_zero]
      -- busy time of the iterate
      have hT : AEM (Rk S n v k) P' (fun ω => Tx (itw S n m ω i) u) := by
        refine AEM.limit (f := fun m' ω => ∑ j ∈ Finset.range (m' + 1),
          (fun y : Fin N → ℝ => if 0 < y i then (1 : ℝ) else 0)
            (fun l => itw S n m ω l (gridR 0 u m' j)) * ((u - 0) / (m' + 1))) (fun m' => ?_) ?_
        · refine AEM.finset_sum _ fun j hj => AEM.mul ?_ (AEM.const _)
          have hj' : j ≤ m' + 1 := by have := Finset.mem_range.1 hj; omega
          have hle : gridR 0 u m' j ≤ u := by
            have := grid_mono hu m' hj'; rwa [grid_last] at this
          exact (ih _ (grid_ge hu m' j) (hle.trans huv) i).comp
            (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
              measurable_const)
        · filter_upwards [hgood'] with ω hω
          exact (det_limits hω.ha (itw S n m ω) (iter_reg hω m).1 (iter_reg hω m).2
            (fun y : Fin N → ℝ => if 0 < y i then (1 : ℝ) else 0)
            (fun y => by split_ifs <;> norm_num) le_rfl hpos).2
      -- routed arrivals of the iterate
      have hR : AEM (Rk S n v k) P'
          (fun ω => routedCount (itw S n m ω) (S.A0 n ω) (fun j => S.θ n j ω) i u) := by
        refine AEM.limit (f := fun m' ω => ∑ j ∈ Finset.range (m' + 1),
          ∑ k' ∈ Finset.Ioc ⌊S.A0 n ω (gridR 0 u m' j)⌋₊ ⌊S.A0 n ω (gridR 0 u m' (j + 1))⌋₊,
            (fun k' (y : Fin N → ℝ) =>
              if k' < k then (if rank y i = S.θ n k' ω then (1 : ℝ) else 0) else 0) k'
              (fun l => itw S n m ω l (gridR 0 u m' j))) (fun m' => ?_) ?_
        · refine AEM.finset_sum _ fun j hj => ?_
          have hj' : j ≤ m' + 1 := by have := Finset.mem_range.1 hj; omega
          have hj'' : j + 1 ≤ m' + 1 := by have := Finset.mem_range.1 hj; omega
          have hgle : ∀ j, j ≤ m' + 1 → gridR 0 u m' j ≤ v := by
            intro j hj
            have := grid_mono hu m' hj; rw [grid_last] at this; exact this.trans huv
          refine AEM.ioc_sum ?_ ?_ fun k' hk' => ?_
          · exact AEM.of_meas _ (Nat.measurable_floor.comp
              (hA0R _ (grid_ge hu m' j) (hgle j hj')))
          · exact AEM.of_meas _ (Nat.measurable_floor.comp
              (hA0R _ (grid_ge hu m' (j + 1)) (hgle (j + 1) hj'')))
          · by_cases hkk : k' < k
            · simp only [hkk, if_true]
              exact (AEM.pi fun l => ih _ (grid_ge hu m' j) (hgle j hj') l).comp₂
                (AEM.of_meas _ (hθR k' hk' hkk))
                (h := fun (y : Fin N → ℝ) (r : Fin N) => if rank y i = r then (1 : ℝ) else 0)
                (rank_eq_meas i)
            · simp only [hkk, if_false]
              exact AEM.const _
        · filter_upwards [hgood', ae_restrict_mem hEv] with ω hω hE
          have := jump_limit' hω.ha (itw S n m ω) (iter_reg hω m).1 (iter_reg hω m).2
            (fun k' (y : Fin N → ℝ) =>
              if k' < k then (if rank y i = S.θ n k' ω then (1 : ℝ) else 0) else 0) le_rfl hpos
          unfold routedCount
          have hI : Finset.Icc 1 ⌊S.A0 n ω u⌋₊ = Finset.Ioc ⌊S.A0 n ω 0⌋₊ ⌊S.A0 n ω u⌋₊ := by
            rw [(S.A0_poisson n).1 ω, Nat.floor_zero, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
          rw [hI]
          convert this using 2
          refine Finset.sum_congr rfl fun k' hk' => ?_
          have : k' < k := lt_of_le_of_lt ((Finset.mem_Ioc.1 hk').2)
            (lt_of_le_of_lt (hmonoA ω u hu huv) hE)
          simp only [this, ↓reduceIte]
          rfl
      refine ((((AEM.of_meas _ (hx0R i)).add (AEM.of_meas _ (hER i u))).add hR).sub
        (hShR i _ hT) |>.comp hmax).congr
        (Eventually.of_forall fun ω => ?_)
      show (if u < 0 then 0 else _) = _
      rw [if_neg (not_lt.2 hu)]
      rfl
  -- the solution is the limit of the iterates
  have hX : AEM (Rk S n v k) P' (fun ω => S.X n i ω v) := by
    refine AEM.limit (f := fun m ω => itw S n m ω i v) (fun m => hIt m v v.2 le_rfl i) ?_
    filter_upwards [hgood'] with ω hω
    obtain ⟨m0, hm0⟩ := iter_agree' hω v.2
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m0, fun m hm => ?_⟩)
    exact (agree_mono hω hm hm0 i v v.2 le_rfl).symm
  obtain ⟨Y, hY, hXY⟩ := hX
  exact ⟨Y, hY, (ae_restrict_iff' hEv).1 hXY⟩

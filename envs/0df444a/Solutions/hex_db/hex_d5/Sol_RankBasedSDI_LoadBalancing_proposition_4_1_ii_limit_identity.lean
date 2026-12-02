-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_4_1_ii_limit_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:24:24.380527+00:00
-- url     : https://prove2.me/submissions/f722c310-5ec6-4d20-90c7-c79e7b0d0223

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
import Theorems.hex_3c.hex_73.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_Uhat_approx
import Theorems.hex_5e.hex_d8.Thm_RankBasedSDI_LoadBalancing_coupling_null_transfer
import Theorems.hex_c8.hex_65.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_i
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_k1
open RankBasedSDI.LoadBalancing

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

theorem phatSharp_lip {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (i : Fin N) (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    |PhatSharp H n ω u i - PhatSharp H n ω s i| ≤ H.lam0 * |u - s| := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable q volume a b := by
    intro a b ha hb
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
  have e : PhatSharp H n ω u i - PhatSharp H n ω s i = H.lam0 * ∫ x in s..u, q x := by
    simp only [PhatSharp]
    rw [← mul_sub]
    congr 1
    exact intervalIntegral.integral_interval_sub_left (hII 0 u le_rfl hu) (hII 0 s le_rfl hs)
  rw [e, abs_mul, abs_of_pos H.lam0_pos]
  refine mul_le_mul_of_nonneg_left ?_ H.lam0_pos.le
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := u) (C := 1)
    (f := q) (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
      exact p_le_one S _)
  rw [Real.norm_eq_abs, one_mul] at this
  exact this
variable {N : ℕ}

/-- Block projections of `ℝ^{5N} = ℝ^N × ℝ^N × ℝ^N × ℝ^N × ℝ^N`. -/
def xp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.castAdd N (Fin.castAdd N (Fin.castAdd N i))))
def lp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.castAdd N (Fin.castAdd N (Fin.natAdd N i))))
def ep (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.castAdd N (Fin.natAdd (N + N) i)))
def sp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.natAdd (N + N + N) i))
def pp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.natAdd (N + N + N + N) i)

theorem recon (v : Fin (N + N + N + N + N) → ℝ) :
    Fin.append (Fin.append (Fin.append (Fin.append (xp v) (lp v)) (ep v)) (sp v)) (pp v) = v := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun p => ?_) j
  · simp only [Fin.append_left]
    refine Fin.addCases (fun a => ?_) (fun s => ?_) a
    · simp only [Fin.append_left]
      refine Fin.addCases (fun a => ?_) (fun e => ?_) a
      · simp only [Fin.append_left]
        refine Fin.addCases (fun x => ?_) (fun l => ?_) a
        · simp only [Fin.append_left]; rfl
        · simp only [Fin.append_right]; rfl
      · simp only [Fin.append_right]; rfl
    · simp only [Fin.append_right]; rfl
  · simp only [Fin.append_right]; rfl

section
variable (x l e s p : Fin N → ℝ)
theorem xp_app : xp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = x := by
  funext i; simp only [xp, Fin.append_left]
theorem lp_app : lp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = l := by
  funext i; simp only [lp, Fin.append_left, Fin.append_right]
theorem ep_app : ep (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = e := by
  funext i; simp only [ep, Fin.append_left, Fin.append_right]
theorem sp_app : sp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = s := by
  funext i; simp only [sp, Fin.append_left, Fin.append_right]
theorem pp_app : pp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = p := by
  funext i; simp only [pp, Fin.append_right]
end
theorem proj_meas (k : Fin (N + N + N + N + N)) : Measurable (fun v : Fin (N + N + N + N + N) → ℝ => v k) :=
  measurable_pi_apply k

theorem xp_meas : Measurable (xp (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem lp_meas : Measurable (lp (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem ep_meas : Measurable (ep (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem sp_meas : Measurable (sp (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem pp_meas : Measurable (pp (N := N)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _


/-! ### Generic real-analysis lemmas -/

theorem unif_of_supDist {m : ℕ} {f : ℕ → ℝ → Fin m → ℝ} {g : ℝ → Fin m → ℝ} {t : ℝ}
    (h : Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ s ∈ Set.Icc 0 t, ∀ j, |f k s j - g s j| < ε := by
  have h1 := (tendsto_order.1 h).2 _ (ENNReal.ofReal_pos.2 hε)
  filter_upwards [h1] with k hk s hs j
  have h2 : ENNReal.ofReal (∑ i, |f k s i - g s i|) < ENNReal.ofReal ε := by
    refine lt_of_le_of_lt ?_ hk
    unfold supDist
    exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
      ENNReal.ofReal (∑ i, |f k r i - g r i|)) s hs le_rfl
  have h3 : ∑ i, |f k s i - g s i| < ε := (ENNReal.ofReal_lt_ofReal_iff hε).1 h2
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun i => |f k s i - g s i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ j)) h3

theorem tendsto_at_of_supDist {m : ℕ} {f : ℕ → ℝ → Fin m → ℝ} {g : ℝ → Fin m → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0)) {s : ℝ}
    (hs : 0 ≤ s) (j : Fin m) : Tendsto (fun k => f k s j) atTop (𝓝 (g s j)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (unif_of_supDist (h s hs) hε)
  exact ⟨K, fun k hk => by rw [Real.dist_eq]; exact hK k hk s ⟨hs, le_rfl⟩ j⟩

theorem abs_iSup_sub_le {ι : Type*} [Nonempty ι] (a b : ι → ℝ) (δ : ℝ)
    (h : ∀ r, |a r - b r| ≤ δ) : |(⨆ r, a r) - ⨆ r, b r| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h (Classical.arbitrary ι))
  by_cases hA : BddAbove (Set.range a)
  · have hB : BddAbove (Set.range b) := by
      obtain ⟨M, hM⟩ := hA
      refine ⟨M + δ, ?_⟩
      rintro _ ⟨r, rfl⟩
      have := hM ⟨r, rfl⟩
      have := (abs_le.1 (h r)).1
      linarith
    rw [abs_le]
    constructor
    · have : (⨆ r, b r) ≤ (⨆ r, a r) + δ := ciSup_le fun r => by
        have := le_ciSup hA r
        have := (abs_le.1 (h r)).1
        linarith
      linarith
    · have : (⨆ r, a r) ≤ (⨆ r, b r) + δ := ciSup_le fun r => by
        have := le_ciSup hB r
        have := (abs_le.1 (h r)).2
        linarith
      linarith
  · have hB : ¬ BddAbove (Set.range b) := by
      rintro ⟨M, hM⟩
      refine hA ⟨M + δ, ?_⟩
      rintro _ ⟨r, rfl⟩
      have := hM ⟨r, rfl⟩
      have := (abs_le.1 (h r)).2
      linarith
    rw [Real.iSup_of_not_bddAbove hA, Real.iSup_of_not_bddAbove hB, sub_zero, abs_zero]
    exact hδ

/-- Index set: nonnegative rationals `r ≤ q`. -/
def RIdx (q : ℚ) : Type := {r : ℚ // 0 ≤ r ∧ r ≤ q}

instance (q : ℚ) : Countable (RIdx q) := by unfold RIdx; infer_instance

theorem rIdx_nonempty {q : ℚ} (hq : 0 ≤ q) : Nonempty (RIdx q) := ⟨⟨0, le_rfl, hq⟩⟩

/-- Rational version of the Skorokhod regulator. -/
noncomputable def regQ (y : ℝ → ℝ) (q : ℚ) : ℝ := ⨆ r : RIdx q, max (-y (r.1 : ℝ)) 0

theorem skReg_eq_regQ (y : ℝ → ℝ) {q : ℚ} (hq : 0 ≤ q)
    (hy : ∀ s : ℝ, 0 ≤ s → s < q → ContinuousWithinAt y (Set.Ici s) s) :
    skorokhodReg y q = regQ y q := by
  have := rIdx_nonempty hq
  set A := (fun s => max (-y s) 0) '' Set.Icc 0 (q : ℝ) with hAdef
  set B := Set.range (fun r : RIdx q => max (-y (r.1 : ℝ)) 0) with hBdef
  have hBA : B ⊆ A := by
    rintro _ ⟨r, rfl⟩
    exact ⟨r.1, ⟨by exact_mod_cast r.2.1, by exact_mod_cast r.2.2⟩, rfl⟩
  have key : ∀ a ∈ A, ∀ M, (∀ b ∈ B, b ≤ M) → a ≤ M := by
    rintro _ ⟨s, ⟨hs0, hsq⟩, rfl⟩ M hM
    rcases eq_or_lt_of_le hsq with hsq' | hsq'
    · rw [hsq']
      exact hM _ ⟨⟨q, hq, le_rfl⟩, rfl⟩
    · have hex : ∀ k : ℕ, ∃ r : ℚ, s < r ∧ (r : ℝ) < min (q : ℝ) (s + 1 / ((k : ℝ) + 1)) := by
        intro k
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact exists_rat_btwn (lt_min hsq' (by linarith))
      choose r hr1 hr2 using hex
      have hrt : Tendsto (fun k => (r k : ℝ)) atTop (𝓝[Set.Ici s] s) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => (hr1 k).le⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (tendsto_const_nhds (x := s)).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun k => (hr1 k).le) (fun k => (hr2 k).le.trans (min_le_right _ _))
      have hc : Tendsto (fun k => max (-y (r k)) 0) atTop (𝓝 (max (-y s) 0)) :=
        ((((hy s hs0 hsq').tendsto).comp hrt).neg).max tendsto_const_nhds
      refine le_of_tendsto' hc fun k => hM _ ⟨⟨r k, ?_, ?_⟩, rfl⟩
      · exact_mod_cast hs0.trans (hr1 k).le
      · exact_mod_cast ((hr2 k).trans_le (min_le_left _ _)).le
  have hBne : B.Nonempty := Set.range_nonempty _
  have hAne : A.Nonempty := hBne.mono hBA
  unfold skorokhodReg regQ
  rw [← hAdef]
  change sSup A = sSup B
  by_cases hB : BddAbove B
  · have hA : BddAbove A := ⟨sSup B, fun a ha => key a ha _ fun b hb => le_csSup hB hb⟩
    exact le_antisymm (csSup_le hAne fun a ha => key a ha _ fun b hb => le_csSup hB hb)
      (csSup_le_csSup hA hBne hBA)
  · have hA : ¬ BddAbove A := fun h => hB (h.mono hBA)
    rw [Real.sSup_of_not_bddAbove hA, Real.sSup_of_not_bddAbove hB]

theorem skReg_monotoneOn {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) :
    MonotoneOn (skorokhodReg u) (Set.Ici 0) := by
  intro a ha b hb hab
  unfold skorokhodReg
  have hbdd : BddAbove ((fun s => max (-u s) 0) '' Set.Icc 0 b) :=
    (isCompact_Icc.image_of_continuousOn (ContinuousOn.sup (continuous_neg.comp_continuousOn
      (hu.mono Set.Icc_subset_Ici_self)) continuousOn_const)).bddAbove
  exact csSup_le_csSup hbdd ⟨_, ⟨a, ⟨ha, le_rfl⟩, rfl⟩⟩
    (Set.image_mono (Set.Icc_subset_Icc le_rfl hab))

/-- Rational approximations from below and above. -/
theorem rat_approx {t : ℝ} (ht : 0 ≤ t) :
    ∃ qd qu : ℕ → ℚ, (∀ k, 0 ≤ qd k ∧ (qd k : ℝ) ≤ t) ∧ (∀ k, t ≤ qu k) ∧
      Tendsto (fun k => (qd k : ℝ)) atTop (𝓝 t) ∧ Tendsto (fun k => (qu k : ℝ)) atTop (𝓝 t) := by
  refine ⟨fun k => (⌊t * ((k : ℝ) + 1)⌋₊ : ℚ) / ((k : ℚ) + 1),
    fun k => (⌈t * ((k : ℝ) + 1)⌉₊ : ℚ) / ((k : ℚ) + 1), fun k => ⟨by positivity, ?_⟩,
    fun k => ?_, ?_, ?_⟩
  · push_cast
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  · push_cast
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k : ℕ => t - 1 / ((k : ℝ) + 1))
      (h := fun _ => t) ?_ tendsto_const_nhds (fun k => ?_) (fun k => ?_)
    · simpa using (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    · push_cast
      have h1 := Nat.lt_floor_add_one (t * ((k : ℝ) + 1))
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have e : t - 1 / ((k : ℝ) + 1) = (t * ((k : ℝ) + 1) - 1) / ((k : ℝ) + 1) := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hk.le
    · push_cast
      rw [div_le_iff₀ (by positivity)]
      exact Nat.floor_le (by positivity)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => t)
      (h := fun k : ℕ => t + 1 / ((k : ℝ) + 1)) tendsto_const_nhds ?_ (fun k => ?_) (fun k => ?_)
    · simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    · push_cast
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    · push_cast
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ t * ((k : ℝ) + 1) by positivity)
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have e : t + 1 / ((k : ℝ) + 1) = (t * ((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right h1.le hk.le


/-! ### Path functionals -/

abbrev Path (N : ℕ) := ℝ≥0 → Fin (N + N + N + N + N) → ℝ

noncomputable def tq (q : ℚ) : ℝ≥0 := Real.toNNReal q

theorem tq_coe {q : ℚ} (hq : 0 ≤ q) : ((tq q : ℝ≥0) : ℝ) = q :=
  Real.coe_toNNReal _ (by exact_mod_cast hq)

noncomputable def uF (mv : Fin N → ℝ) (i : Fin N) (f : Path N) (s : ℝ≥0) : ℝ :=
  xp (f 0) i + ep (f s) i - sp (f s) i + mv i * s + pp (f s) i

noncomputable def yF (mv : Fin N → ℝ) (i : Fin N) (f : Path N) : ℝ → ℝ :=
  fun s => uF mv i f (Real.toNNReal s)

noncomputable def ΦId (mv : Fin N → ℝ) (i : Fin N) (q : ℚ) (f : Path N) : ℝ :=
  |lp (f (tq q)) i - regQ (yF mv i f) q| + |xp (f (tq q)) i - uF mv i f (tq q) - lp (f (tq q)) i|

noncomputable def ΦLip (lam : ℝ) (i : Fin N) (q r : ℚ) (f : Path N) : ℝ :=
  max (|pp (f (tq q)) i - pp (f (tq r)) i| - lam * |(q : ℝ) - r|) 0

theorem coord_meas (pr : (Fin (N + N + N + N + N) → ℝ) → Fin N → ℝ) (hpr : Measurable pr)
    (s : ℝ≥0) (i : Fin N) : Measurable (fun f : Path N => pr (f s) i) :=
  (measurable_pi_apply i).comp (hpr.comp (measurable_pi_apply s))

theorem uF_meas (mv : Fin N → ℝ) (i : Fin N) (s : ℝ≥0) : Measurable (fun f : Path N => uF mv i f s) := by
  unfold uF
  exact ((((coord_meas _ xp_meas 0 i).add (coord_meas _ ep_meas s i)).sub
    (coord_meas _ sp_meas s i)).add measurable_const).add (coord_meas _ pp_meas s i)

theorem ΦId_meas (mv : Fin N → ℝ) (i : Fin N) (q : ℚ) : Measurable (ΦId (N := N) mv i q) := by
  unfold ΦId
  have hreg : Measurable (fun f : Path N => regQ (yF mv i f) q) := by
    unfold regQ
    exact Measurable.iSup fun r => ((uF_meas mv i _).neg).max measurable_const
  exact ((coord_meas _ lp_meas _ i).sub hreg).abs.add
    (((coord_meas _ xp_meas _ i).sub (uF_meas mv i _)).sub (coord_meas _ lp_meas _ i)).abs

theorem ΦLip_meas (lam : ℝ) (i : Fin N) (q r : ℚ) : Measurable (ΦLip (N := N) lam i q r) := by
  unfold ΦLip
  exact (((coord_meas _ pp_meas _ i).sub (coord_meas _ pp_meas _ i)).abs.sub
    measurable_const).max measurable_const

theorem coord_meas0 (pr : (Fin (N + N + N + N + N) → ℝ) → Fin N → ℝ) (hpr : Measurable pr)
    (i : Fin N) : Measurable (fun f : Path N => |pr (f 0) i|) :=
  (coord_meas pr hpr 0 i).abs

/-- Pointwise convergence of a projected coordinate. -/
theorem proj_tendsto (pr : (Fin (N + N + N + N + N) → ℝ) → Fin N → ℝ)
    (hpr : ∀ i, ∃ j, ∀ v, pr v i = v j)
    {f : ℕ → ℝ → Fin (N + N + N + N + N) → ℝ} {g : ℝ → Fin (N + N + N + N + N) → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0)) (s : ℝ≥0) (i : Fin N) :
    Tendsto (fun k => pr (f k s) i) atTop (𝓝 (pr (g s) i)) := by
  obtain ⟨j, hj⟩ := hpr i
  simp only [hj]
  exact tendsto_at_of_supDist h s.2 j

theorem xp_c (i : Fin N) : ∃ j, ∀ v : Fin (N + N + N + N + N) → ℝ, xp v i = v j := ⟨_, fun _ => rfl⟩
theorem lp_c (i : Fin N) : ∃ j, ∀ v : Fin (N + N + N + N + N) → ℝ, lp v i = v j := ⟨_, fun _ => rfl⟩
theorem ep_c (i : Fin N) : ∃ j, ∀ v : Fin (N + N + N + N + N) → ℝ, ep v i = v j := ⟨_, fun _ => rfl⟩
theorem sp_c (i : Fin N) : ∃ j, ∀ v : Fin (N + N + N + N + N) → ℝ, sp v i = v j := ⟨_, fun _ => rfl⟩
theorem pp_c (i : Fin N) : ∃ j, ∀ v : Fin (N + N + N + N + N) → ℝ, pp v i = v j := ⟨_, fun _ => rfl⟩

theorem uF_tendsto (mv : Fin N → ℝ) (i : Fin N)
    {f : ℕ → ℝ → Fin (N + N + N + N + N) → ℝ} {g : ℝ → Fin (N + N + N + N + N) → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0)) (s : ℝ≥0) :
    Tendsto (fun k => uF mv i (fun t => f k t) s) atTop (𝓝 (uF mv i (fun t => g t) s)) := by
  unfold uF
  exact ((((proj_tendsto _ xp_c h 0 i).add (proj_tendsto _ ep_c h s i)).sub
    (proj_tendsto _ sp_c h s i)).add tendsto_const_nhds).add (proj_tendsto _ pp_c h s i)

theorem regQ_tendsto (mv : Fin N → ℝ) (i : Fin N) {q : ℚ} (hq : 0 ≤ q)
    {f : ℕ → ℝ → Fin (N + N + N + N + N) → ℝ} {g : ℝ → Fin (N + N + N + N + N) → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0)) :
    Tendsto (fun k => regQ (yF mv i (fun t => f k t)) q) atTop
      (𝓝 (regQ (yF mv i (fun t => g t)) q)) := by
  have := rIdx_nonempty hq
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨K, hK⟩ := eventually_atTop.1 (unif_of_supDist (h q hq') (show 0 < ε / 5 by positivity))
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_iSup_sub_le _ _ (4 * (ε / 5)) fun r => ?_) (by linarith)
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast r.2.1
  have hrq : (r.1 : ℝ) ≤ q := by exact_mod_cast r.2.2
  have hcr : ((Real.toNNReal (r.1 : ℝ) : ℝ≥0) : ℝ) = r.1 := Real.coe_toNNReal _ hr0
  simp only [yF, uF, hcr, NNReal.coe_zero]
  obtain ⟨jx, hjx⟩ := xp_c (N := N) i
  obtain ⟨je, hje⟩ := ep_c (N := N) i
  obtain ⟨js, hjs⟩ := sp_c (N := N) i
  obtain ⟨jp, hjp⟩ := pp_c (N := N) i
  simp only [hjx, hje, hjs, hjp]
  have h1 := hK k hk 0 ⟨le_rfl, hq'⟩ jx
  have h2 := hK k hk _ ⟨hr0, hrq⟩ je
  have h3 := hK k hk _ ⟨hr0, hrq⟩ js
  have h4 := hK k hk _ ⟨hr0, hrq⟩ jp
  rw [abs_lt] at h1 h2 h3 h4
  rw [abs_le]
  constructor <;> linarith


theorem Z_nonneg {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, ∀ j, 0 ≤ S.Z n i j ω := by
  rw [ae_all_iff]
  intro j
  rcases j with _ | k
  · exact Filter.Eventually.of_forall fun ω => by
      rcases S.initial n i ω with h | h
      · exact h.2.ge
      · exact h.2.le
  · have hlaw := S.Z_law n i k
    have hm : MeasurableSet {x : ℝ | x < 0} := measurableSet_Iio
    have h0 : S.P {ω | S.Z n i (k + 1) ω < 0} = 0 := by
      rw [hlaw.measure_eq hm, Measure.map_apply (f := fun x : ℝ => x / S.mu n i) (by fun_prop) hm]
      have : (fun x : ℝ => x / S.mu n i) ⁻¹' {x | x < 0} = Set.Iio 0 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Iio]
        constructor
        · intro h
          by_contra h'
          push Not at h'
          exact absurd h (not_lt.2 (div_nonneg h' (S.mu_pos n i).le))
        · intro h
          exact div_neg_of_neg_of_pos h (S.mu_pos n i)
      rw [this]
      exact S.Φser_nonneg i
    rw [ae_iff]
    simpa only [not_le] using h0


/-- The first service time `Zⁿᵢ(1)` is a.s. positive. -/
theorem Z1_pos {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, 0 < S.Z n i 1 ω := by
  have hlaw := S.Z_law n i 0
  have hm : MeasurableSet {x : ℝ | x ≤ 0} := measurableSet_Iic
  have h0 : S.P {ω | S.Z n i (0 + 1) ω ≤ 0} = 0 := by
    rw [hlaw.measure_eq hm, Measure.map_apply (f := fun x : ℝ => x / S.mu n i) (by fun_prop) hm]
    have : (fun x : ℝ => x / S.mu n i) ⁻¹' {x | x ≤ 0} = Set.Iio 0 ∪ {0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio,
        Set.mem_singleton_iff]
      rw [div_nonpos_iff]
      have := S.mu_pos n i
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · linarith
        · rcases h1.lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr h
      · rintro (h | h)
        · exact Or.inr ⟨h.le, this.le⟩
        · exact Or.inr ⟨h.le, this.le⟩
    rw [this]
    refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le'
    rw [S.Φser_nonneg i, S.Φser_no_atom i, add_zero]
  rw [ae_iff]
  simpa only [not_lt, zero_add] using h0


/-! ### Prelimit estimates -/

theorem shat0_le {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) : ∀ᵐ ω ∂S.P, |Shat S n ω 0 i| ≤ (Real.sqrt n)⁻¹ := by
  filter_upwards [S.service n i, Z_nonneg S n i, Z1_pos S n i] with ω hserv hz hz1
  obtain ⟨k, hSk, hpk⟩ := hserv 0 le_rfl
  have hk : k ≤ 1 := by
    have hle : potentialService (fun j => S.Z n i j ω) 0 ≤ 1 := by
      unfold potentialService
      refine iSup₂_le fun k' hk' => ?_
      by_contra hcon
      push Not at hcon
      have h2 : 2 ≤ k' := by
        have : (1 : ℕ∞) < k' := hcon
        exact_mod_cast this
      have := Finset.single_le_sum (f := fun j => S.Z n i j ω) (fun j _ => hz j)
        (show 1 ∈ Finset.range k' by simp; omega)
      linarith
    rw [hpk] at hle
    exact_mod_cast hle
  simp only [Shat, hSk, mul_zero, sub_zero]
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    div_eq_mul_inv]
  have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  have h3 : 0 ≤ (Real.sqrt n)⁻¹ := by positivity
  nlinarith

theorem phatSharp_zero {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) : PhatSharp H n ω 0 = 0 := by
  funext i; simp [PhatSharp]

theorem ehat_zero {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) (ω : Ω) : Ehat S n ω 0 = 0 := by
  funext i; simp [Ehat, (S.E_poisson n i).1 ω]

/-- The scaled 5-tuple as a path. -/
noncomputable def Z5 {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) : Fin (N + N + N + N + N) → ℝ :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (Xhat S n ω t) (Lhat S n ω t)) (Ehat S n ω t)) (Shat S n ω t)) (PhatSharp H n ω t)

theorem uhat_rc {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (i : Fin N) (ω : Ω)
    (hX : ∀ t : ℝ, 0 ≤ t → Xhat S n ω t i = Uhat H n ω t i + Lhat S n ω t i)
    (hL : IsC0Up (fun t => Lhat S n ω t i)) (s : ℝ) (hs : 0 ≤ s) :
    ContinuousWithinAt (fun t => Uhat H n ω t i) (Set.Ici s) s := by
  have h1 : ContinuousWithinAt (fun t => Xhat S n ω t i) (Set.Ici s) s := by
    simp only [Xhat]
    exact ((S.X_cadlag n i ω).1 s hs).div_const _
  have h2 : ContinuousWithinAt (fun t => Lhat S n ω t i) (Set.Ici s) s :=
    (hL.1 s hs).mono (Set.Ici_subset_Ici.2 hs)
  refine (h1.sub h2).congr (fun t ht => ?_) ?_
  · have := hX t (hs.trans ht); simp only [Pi.sub_apply]; linarith
  · have := hX s hs; simp only [Pi.sub_apply]; linarith


theorem Z5_xp {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) : xp (Z5 H n ω t) = Xhat S n ω t := xp_app _ _ _ _ _
theorem Z5_lp {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) : lp (Z5 H n ω t) = Lhat S n ω t := lp_app _ _ _ _ _
theorem Z5_ep {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) : ep (Z5 H n ω t) = Ehat S n ω t := ep_app _ _ _ _ _
theorem Z5_sp {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) : sp (Z5 H n ω t) = Shat S n ω t := sp_app _ _ _ _ _
theorem Z5_pp {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) : pp (Z5 H n ω t) = PhatSharp H n ω t :=
  pp_app _ _ _ _ _

theorem phiId_small {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (i : Fin N) {q : ℚ} (hq : 0 ≤ q) (ω : Ω)
    (hω : (∀ t : ℝ, 0 ≤ t → Xhat S n ω t i = Uhat H n ω t i + Lhat S n ω t i) ∧
      IsC0Up (fun t => Lhat S n ω t i) ∧
      StieltjesComplementary (fun t => Xhat S n ω t i) (fun t => Lhat S n ω t i) ∧
      (∀ t : ℝ, 0 ≤ t →
        Xhat S n ω t i = Uhat H n ω t i + skorokhodReg (fun s => Uhat H n ω s i) t ∧
        Lhat S n ω t i = skorokhodReg (fun s => Uhat H n ω s i) t))
    {δ : ℝ} (hδ : 0 < δ)
    (hD : supDist (fun t i => Uhat H n ω t i - (Xhat S n ω 0 i + Ehat S n ω t i -
      Shat S n ω t i + driftM H i * t + PhatSharp H n ω t i)) (fun _ _ => 0) q < ENNReal.ofReal δ) :
    ΦId (driftM H) i q (fun t => Z5 H n ω t) < 2 * δ := by
  obtain ⟨hX, hL, -, hreg⟩ := hω
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  set ua : ℝ → ℝ := fun t => Xhat S n ω 0 i + Ehat S n ω t i - Shat S n ω t i +
    driftM H i * t + PhatSharp H n ω t i with hua
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) q, |Uhat H n ω s i - ua s| < δ := by
    intro s hs
    have h2 : ENNReal.ofReal (∑ j, |(Uhat H n ω s j - (Xhat S n ω 0 j + Ehat S n ω s j -
        Shat S n ω s j + driftM H j * s + PhatSharp H n ω s j)) - 0|) < ENNReal.ofReal δ := by
      refine lt_of_le_of_lt ?_ hD
      unfold supDist
      exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc (0 : ℝ) q) =>
        ENNReal.ofReal (∑ j, |(Uhat H n ω r j - (Xhat S n ω 0 j + Ehat S n ω r j -
        Shat S n ω r j + driftM H j * r + PhatSharp H n ω r j)) - 0|)) s hs le_rfl
    have h3 := (ENNReal.ofReal_lt_ofReal_iff hδ).1 h2
    refine lt_of_le_of_lt ?_ h3
    have := Finset.single_le_sum (f := fun j => |(Uhat H n ω s j - (Xhat S n ω 0 j +
      Ehat S n ω s j - Shat S n ω s j + driftM H j * s + PhatSharp H n ω s j)) - 0|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    simpa [hua] using this
  have hyF : ∀ r : RIdx q, yF (driftM H) i (fun t => Z5 H n ω t) (r.1 : ℝ) = ua r.1 := by
    intro r
    have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast r.2.1
    simp only [yF, uF, Z5_xp, Z5_ep, Z5_sp, Z5_pp, NNReal.coe_zero, Real.coe_toNNReal _ hr0, hua]
  have hregU : skorokhodReg (fun s => Uhat H n ω s i) q = regQ (fun s => Uhat H n ω s i) q :=
    skReg_eq_regQ _ hq fun s hs _ => uhat_rc H n i ω hX hL s hs
  have hfirst : |regQ (fun s => Uhat H n ω s i) q - regQ (yF (driftM H) i (fun t => Z5 H n ω t)) q|
      ≤ δ := by
    have := rIdx_nonempty hq
    unfold regQ
    refine abs_iSup_sub_le _ _ δ fun r => ?_
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [hyF r, neg_sub_neg, abs_sub_comm]
    exact (hbd r.1 ⟨by exact_mod_cast r.2.1, by exact_mod_cast r.2.2⟩).le
  have hsecond : |Uhat H n ω q i - ua q| < δ := hbd q ⟨hq', le_rfl⟩
  unfold ΦId
  simp only [Z5_xp, Z5_lp, tq_coe hq, uF, Z5_ep, Z5_sp, Z5_pp, NNReal.coe_zero]
  have hLq : Lhat S n ω q i = regQ (fun s => Uhat H n ω s i) q := (hreg q hq').2.trans hregU
  rw [hLq, hX q hq', hLq]
  have e2 : Uhat H n ω (q : ℝ) i + regQ (fun s => Uhat H n ω s i) q - (Xhat S n ω 0 i +
      Ehat S n ω q i - Shat S n ω q i + driftM H i * q + PhatSharp H n ω q i) -
      regQ (fun s => Uhat H n ω s i) q = Uhat H n ω q i - ua q := by simp only [hua]; ring
  rw [e2]
  linarith


theorem prob_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (V : ℕ → Ω → ℝ)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hV : ∀ n, ∀ᵐ ω ∂P, |V n ω| ≤ b n) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |V n ω|}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.1 hb).2 ε hε] with n hn
  symm
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hV n))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro h
  linarith

theorem phiId_prob {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ)) (hIC : IC0 S μ₀) (i : Fin N)
    {q : ℚ} (hq : 0 ≤ q) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.P {ω | ε ≤ |ΦId (driftM H) i q
      (fun t => Z5 H n ω t)|}) atTop (𝓝 0) := by
  intro ε hε
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hD := proposition_4_1_ii_Uhat_approx S H μ₀ hIC q hq' (ε / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD (fun n => zero_le)
    fun n => measure_mono_ae ?_
  filter_upwards [lemma_4_4_i S H n i] with ω hω hmem
  change ε ≤ |ΦId (driftM H) i q (fun t => Z5 H n ω t)| at hmem
  show ENNReal.ofReal (ε / 2) ≤ _
  by_contra hlt
  push Not at hlt
  have := phiId_small H n i hq ω hω (half_pos hε) hlt
  have h0 : 0 ≤ ΦId (driftM H) i q (fun t => Z5 H n ω t) := by
    unfold ΦId; positivity
  rw [abs_of_nonneg h0] at hmem
  linarith

theorem seq_lim {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (q : ℕ → ℚ) (hq0 : ∀ k, (0 : ℝ) ≤ q k) (hqt : Tendsto (fun k => (q k : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun k => f (q k)) atTop (𝓝 (f t)) :=
  (hf t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hqt, Eventually.of_forall hq0⟩)

end Aux_RankBasedSDI_k1

open Aux_RankBasedSDI_k1 RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Ω' : Type) [mΩ' : MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X L E Sl Pl : Ω' → ℝ → Fin N → ℝ)
    (hcont : ∀ᵐ ω ∂P', ∀ i : Fin N, ContinuousOn (fun t => X ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => L ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => E ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => Sl ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => Pl ω t i) (Set.Ici 0))
    (hlim : CouplingConverges S.P P'
      (fun k ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (Xhat S (φ k) ω t) (Lhat S (φ k) ω t)) (Ehat S (φ k) ω t)) (Shat S (φ k) ω t))
        (PhatSharp H (φ k) ω t))
      (fun ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (X ω t) (L ω t)) (E ω t)) (Sl ω t)) (Pl ω t))) :
    ∀ᵐ ω ∂P', ∀ i : Fin N,
      E ω 0 i = 0 ∧ Sl ω 0 i = 0 ∧ Pl ω 0 i = 0 ∧
      LipschitzOnWith (Real.toNNReal H.lam0) (fun t => Pl ω t i) (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        L ω t i = skorokhodReg
          (fun s => X ω 0 i + E ω s i - Sl ω s i + driftM H i * s + Pl ω s i) t ∧
        X ω t i = X ω 0 i + E ω t i - Sl ω t i + driftM H i * t + Pl ω t i + L ω t i := by
  have := S.isProbability
  set Zl : Ω' → ℝ → Fin (N + N + N + N + N) → ℝ := fun ω t => Fin.append (Fin.append
    (Fin.append (Fin.append (X ω t) (L ω t)) (E ω t)) (Sl ω t)) (Pl ω t) with hZl
  have hZx : ∀ ω t, xp (Zl ω t) = X ω t := fun _ _ => xp_app _ _ _ _ _
  have hZlp : ∀ ω t, lp (Zl ω t) = L ω t := fun _ _ => lp_app _ _ _ _ _
  have hZe : ∀ ω t, ep (Zl ω t) = E ω t := fun _ _ => ep_app _ _ _ _ _
  have hZs : ∀ ω t, sp (Zl ω t) = Sl ω t := fun _ _ => sp_app _ _ _ _ _
  have hZp : ∀ ω t, pp (Zl ω t) = Pl ω t := fun _ _ => pp_app _ _ _ _ _
  have hlim' : CouplingConverges S.P P' (fun k ω t => Z5 H (φ k) ω t) Zl := hlim
  have T : ∀ Φ : Path N → ℝ, Measurable Φ →
      (∀ (f : ℕ → ℝ → Fin (N + N + N + N + N) → ℝ) (g : ℝ → Fin (N + N + N + N + N) → ℝ),
        (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0)) →
        Tendsto (fun k => Φ (fun t => f k t)) atTop (𝓝 0) → Φ (fun t => g t) = 0) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.P {ω | ε ≤ |Φ (fun t => Z5 H n ω t)|}) atTop (𝓝 0)) →
      ∀ᵐ ω ∂P', Φ (fun t => Zl ω t) = 0 := by
    intro Φ hm hc hp
    exact coupling_null_transfer S.P P' _ Zl hlim' Φ hm hc
      (fun ε hε => (hp ε hε).comp hφ.tendsto_atTop)
  have hsq : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hE : ∀ i : Fin N, ∀ᵐ ω ∂P', |ep (Zl ω ((0 : ℝ≥0) : ℝ)) i| = 0 := fun i =>
    T (fun f => |ep (f 0) i|) (coord_meas0 _ ep_meas i)
      (fun f g h hk => tendsto_nhds_unique ((proj_tendsto _ ep_c h 0 i).abs) hk)
      (prob_of_ae_bound S.P _ (fun _ => 0) tendsto_const_nhds fun n =>
        Eventually.of_forall fun ω => by simp [Z5_ep, ehat_zero])
  have hS : ∀ i : Fin N, ∀ᵐ ω ∂P', |sp (Zl ω ((0 : ℝ≥0) : ℝ)) i| = 0 := fun i =>
    T (fun f => |sp (f 0) i|) (coord_meas0 _ sp_meas i)
      (fun f g h hk => tendsto_nhds_unique ((proj_tendsto _ sp_c h 0 i).abs) hk)
      (prob_of_ae_bound S.P _ _ hsq fun n => by
        filter_upwards [shat0_le S n i] with ω hω
        simpa [Z5_sp] using hω)
  have hP : ∀ i : Fin N, ∀ᵐ ω ∂P', |pp (Zl ω ((0 : ℝ≥0) : ℝ)) i| = 0 := fun i =>
    T (fun f => |pp (f 0) i|) (coord_meas0 _ pp_meas i)
      (fun f g h hk => tendsto_nhds_unique ((proj_tendsto _ pp_c h 0 i).abs) hk)
      (prob_of_ae_bound S.P _ (fun _ => 0) tendsto_const_nhds fun n =>
        Eventually.of_forall fun ω => by simp [Z5_pp, phatSharp_zero])
  have hLip : ∀ (i : Fin N) (q r : {q : ℚ // 0 ≤ q}), ∀ᵐ ω ∂P',
      ΦLip H.lam0 i q.1 r.1 (fun t => Zl ω t) = 0 := fun i q r =>
    T (ΦLip H.lam0 i q.1 r.1) (ΦLip_meas _ i _ _)
      (fun f g h hk => tendsto_nhds_unique ((((proj_tendsto _ pp_c h (tq q.1) i).sub
        (proj_tendsto _ pp_c h (tq r.1) i)).abs.sub tendsto_const_nhds).max tendsto_const_nhds) hk)
      (prob_of_ae_bound S.P _ (fun _ => 0) tendsto_const_nhds fun n =>
        Eventually.of_forall fun ω => by
          have hq0 : (0 : ℝ) ≤ q.1 := by exact_mod_cast q.2
          have hr0 : (0 : ℝ) ≤ r.1 := by exact_mod_cast r.2
          have := phatSharp_lip H n ω i r.1 q.1 hr0 hq0
          unfold ΦLip
          simp only [Z5_pp, tq_coe q.2, tq_coe r.2]
          rw [max_eq_right (by linarith), abs_zero])
  have hId : ∀ (i : Fin N) (q : {q : ℚ // 0 ≤ q}), ∀ᵐ ω ∂P',
      ΦId (driftM H) i q.1 (fun t => Zl ω t) = 0 := fun i q =>
    T (ΦId (driftM H) i q.1) (ΦId_meas _ i _)
      (fun f g h hk => tendsto_nhds_unique (((proj_tendsto _ lp_c h (tq q.1) i).sub
        (regQ_tendsto (driftM H) i q.2 h)).abs.add ((((proj_tendsto _ xp_c h (tq q.1) i).sub
        (uF_tendsto _ i h (tq q.1))).sub (proj_tendsto _ lp_c h (tq q.1) i)).abs)) hk)
      (phiId_prob S H μ₀ hIC i q.2)
  filter_upwards [ae_all_iff.2 hE, ae_all_iff.2 hS, ae_all_iff.2 hP,
    ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 (hLip i q),
    ae_all_iff.2 fun i => ae_all_iff.2 (hId i), hcont] with ω h1 h2 h3 h4 h5 h6 i
  obtain ⟨hXc, hLc, hEc, hSc, hPc⟩ := h6 i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h1 i; rw [NNReal.coe_zero, hZe] at this; exact abs_eq_zero.1 this
  · have := h2 i; rw [NNReal.coe_zero, hZs] at this; exact abs_eq_zero.1 this
  · have := h3 i; rw [NNReal.coe_zero, hZp] at this; exact abs_eq_zero.1 this
  · have hrat : ∀ q r : ℚ, 0 ≤ q → 0 ≤ r →
        |Pl ω q i - Pl ω r i| ≤ H.lam0 * |(q : ℝ) - r| := by
      intro q r hq hr
      have := h4 i ⟨q, hq⟩ ⟨r, hr⟩
      unfold ΦLip at this
      simp only [tq_coe hq, tq_coe hr, hZp] at this
      have := max_eq_right_iff.1 this
      linarith
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ H.lam0_pos.le]
    obtain ⟨-, qx, -, hqx, -, hqxt⟩ := rat_approx (Set.mem_Ici.1 hx)
    obtain ⟨-, qy, -, hqy, -, hqyt⟩ := rat_approx (Set.mem_Ici.1 hy)
    have hx0 : ∀ k, (0 : ℝ) ≤ qx k := fun k => (Set.mem_Ici.1 hx).trans (hqx k)
    have hy0 : ∀ k, (0 : ℝ) ≤ qy k := fun k => (Set.mem_Ici.1 hy).trans (hqy k)
    have l1 := seq_lim hPc (Set.mem_Ici.1 hx) qx hx0 hqxt
    have l2 := seq_lim hPc (Set.mem_Ici.1 hy) qy hy0 hqyt
    exact le_of_tendsto_of_tendsto' (l1.sub l2).abs (((hqxt.sub hqyt).abs).const_mul _)
      fun k => hrat (qx k) (qy k) (by exact_mod_cast hx0 k) (by exact_mod_cast hy0 k)
  · set U : ℝ → ℝ := fun s => X ω 0 i + E ω s i - Sl ω s i + driftM H i * s + Pl ω s i with hU
    have hUc : ContinuousOn U (Set.Ici 0) :=
      (((continuousOn_const.add hEc).sub hSc).add (continuousOn_const.mul continuousOn_id)).add hPc
    have hratId : ∀ q : ℚ, 0 ≤ q → L ω q i = skorokhodReg U q ∧ X ω q i = U q + L ω q i := by
      intro q hq
      have h := h5 i ⟨q, hq⟩
      unfold ΦId at h
      have hA := abs_nonneg (lp ((fun t : ℝ≥0 => Zl ω t) (tq q)) i -
        regQ (yF (driftM H) i fun t => Zl ω t) q)
      have hB := abs_nonneg (xp ((fun t : ℝ≥0 => Zl ω t) (tq q)) i -
        uF (driftM H) i (fun t => Zl ω t) (tq q) - lp ((fun t : ℝ≥0 => Zl ω t) (tq q)) i)
      have hA0 := abs_eq_zero.1 (le_antisymm (by linarith) hA)
      have hB0 := abs_eq_zero.1 (le_antisymm (by linarith) hB)
      have hreg : regQ (yF (driftM H) i fun t => Zl ω t) q = regQ U q := by
        unfold regQ
        congr 1
        funext r
        have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast r.2.1
        simp only [yF, uF, Real.coe_toNNReal _ hr0, NNReal.coe_zero, hZx, hZe, hZs, hZp, hU]
      have hsk : regQ U q = skorokhodReg U q :=
        (skReg_eq_regQ U hq fun s hs _ => (hUc s hs).mono (Set.Ici_subset_Ici.2 hs)).symm
      simp only [tq_coe hq, hZlp, hZx, uF, hZe, hZs, hZp, NNReal.coe_zero] at hA0 hB0
      rw [hreg, hsk] at hA0
      constructor
      · linarith
      · simp only [hU]; linarith
    intro t ht
    obtain ⟨qd, qu, hqd, hqu, hqdt, hqut⟩ := rat_approx ht
    have hqu0 : ∀ k, (0 : ℝ) ≤ qu k := fun k => ht.trans (hqu k)
    have hqd0 : ∀ k, (0 : ℝ) ≤ qd k := fun k => by exact_mod_cast (hqd k).1
    have hmono := skReg_monotoneOn hUc
    constructor
    · refine le_antisymm ?_ ?_
      · refine le_of_tendsto (seq_lim hLc ht qd hqd0 hqdt) (Eventually.of_forall fun k => ?_)
        rw [(hratId (qd k) (hqd k).1).1]
        exact hmono (Set.mem_Ici.2 (hqd0 k)) (Set.mem_Ici.2 ht) (hqd k).2
      · refine ge_of_tendsto (seq_lim hLc ht qu hqu0 hqut) (Eventually.of_forall fun k => ?_)
        rw [(hratId (qu k) (by exact_mod_cast hqu0 k)).1]
        exact hmono (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (hqu0 k)) (hqu k)
    · refine tendsto_nhds_unique (seq_lim hXc ht qu hqu0 hqut) ?_
      refine ((seq_lim hUc ht qu hqu0 hqut).add (seq_lim hLc ht qu hqu0 hqut)).congr fun k => ?_
      exact (hratId (qu k) (by exact_mod_cast hqu0 k)).2.symm

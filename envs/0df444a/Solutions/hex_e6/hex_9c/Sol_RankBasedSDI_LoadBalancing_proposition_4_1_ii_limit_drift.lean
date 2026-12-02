-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_4_1_ii_limit_drift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:43:16.560955+00:00
-- url     : https://prove2.me/submissions/1928e8b9-5a29-481e-87c0-300bc791a29f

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
import Theorems.hex_5e.hex_d8.Thm_RankBasedSDI_LoadBalancing_coupling_null_transfer
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_k2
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

abbrev Path (N : ℕ) := ℝ≥0 → Fin (N + N + N + N + N) → ℝ

noncomputable def tq (q : ℚ) : ℝ≥0 := Real.toNNReal q

theorem tq_coe {q : ℚ} (hq : 0 ≤ q) : ((tq q : ℝ≥0) : ℝ) = q :=
  Real.coe_toNNReal _ (by exact_mod_cast hq)

theorem coord_meas (pr : (Fin (N + N + N + N + N) → ℝ) → Fin N → ℝ) (hpr : Measurable pr)
    (s : ℝ≥0) (i : Fin N) : Measurable (fun f : Path N => pr (f s) i) :=
  (measurable_pi_apply i).comp (hpr.comp (measurable_pi_apply s))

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

/-- The scaled 5-tuple as a path. -/
noncomputable def Z5 {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) : Fin (N + N + N + N + N) → ℝ :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (Xhat S n ω t) (Lhat S n ω t)) (Ehat S n ω t)) (Shat S n ω t)) (PhatSharp H n ω t)

theorem Z5_xp {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) : xp (Z5 H n ω t) = Xhat S n ω t := xp_app _ _ _ _ _
theorem Z5_pp {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) : pp (Z5 H n ω t) = PhatSharp H n ω t :=
  pp_app _ _ _ _ _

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

theorem rc_union {N : ℕ} (x : Fin N → ℝ) (k : Fin N) :
    rankCount x k = ((Finset.univ.filter (fun l => x l < x k)) ∪
      (Finset.univ.filter (fun l => l ≤ k ∧ x l = x k))).card := by
  unfold rankCount
  rw [Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro l _ h1 h2
  exact absurd h2.2 (ne_of_lt h1)

theorem rc_lt {N : ℕ} (x : Fin N → ℝ) (i j : Fin N)
    (h : x i < x j ∨ (x i = x j ∧ i < j)) : rankCount x i < rankCount x j := by
  rw [rc_union, rc_union]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, ?_, ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩)
    · intro hj
      rcases Finset.mem_union.mp hj with hj | hj
      · have := (Finset.mem_filter.mp hj).2
        rcases h with h | h
        · linarith
        · linarith [h.1]
      · obtain ⟨hji, hxe⟩ := (Finset.mem_filter.mp hj).2
        rcases h with h | h
        · linarith
        · exact absurd h.2 (not_lt.mpr hji)
  · intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · have := (Finset.mem_filter.mp hl).2
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rcases h with h | h
      · linarith
      · linarith [h.1]
    · obtain ⟨hli, hxe⟩ := (Finset.mem_filter.mp hl).2
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hli h.2.le, by rw [hxe, h.1]⟩)

theorem rank_val {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : (rank x i).val = rankCount x i - 1 := rfl

theorem rank_lt {N : ℕ} (x : Fin N → ℝ) (i j : Fin N)
    (h : x i < x j ∨ (x i = x j ∧ i < j)) : rank x i < rank x j := by
  rw [Fin.lt_iff_val_lt_val, rank_val, rank_val]
  have h1 := rc_lt x i j h
  have h2 := (rankCount_mem x i).1
  omega

theorem rank_inj {N : ℕ} (x : Fin N → ℝ) : Function.Injective (rank x) := by
  intro i j hij
  by_contra hne
  rcases lt_trichotomy (x i) (x j) with h | h | h
  · exact absurd hij (ne_of_lt (rank_lt x i j (Or.inl h)))
  · rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd hij (ne_of_lt (rank_lt x i j (Or.inr ⟨h, h'⟩)))
    · exact absurd hij.symm (ne_of_lt (rank_lt x j i (Or.inr ⟨h.symm, h'⟩)))
  · exact absurd hij.symm (ne_of_lt (rank_lt x j i (Or.inl h)))


theorem rankDrift_mem {N : ℕ} (b : Fin N → ℝ) (y z : Fin N → ℝ)
    (h : ∀ i j, z i < z j → y i < y j) :
    rankDrift b y ∈ (fun π : Equiv.Perm (Fin N) => b ∘ π) '' permSet z := by
  refine ⟨Equiv.ofBijective (rank y) (Finite.injective_iff_bijective.1 (rank_inj y)), ?_, rfl⟩
  intro i j hij
  exact rank_lt y i j (Or.inl (h i j hij))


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

/-! ### The bad event -/

/-- Permutations respecting the strict order constraints listed in `D`. -/
def permD (D : Finset (Fin N × Fin N)) : Set (Equiv.Perm (Fin N)) :=
  {π | ∀ p ∈ D, π p.1 < π p.2}

/-- The closed convex set `conv {b ∘ π : π ∈ permD D}`. -/
def KD (b : Fin N → ℝ) (D : Finset (Fin N × Fin N)) : Set (Fin N → ℝ) :=
  convexHull ℝ ((fun π : Equiv.Perm (Fin N) => b ∘ π) '' permD D)

theorem KD_closed (b : Fin N → ℝ) (D : Finset (Fin N × Fin N)) : IsClosed (KD b D) :=
  (((Set.toFinite (permD D)).image (fun π : Equiv.Perm (Fin N) => b ∘ π)).isCompact_convexHull
    (𝕜 := ℝ)).isClosed

theorem KD_convex (b : Fin N → ℝ) (D : Finset (Fin N × Fin N)) : Convex ℝ (KD b D) :=
  convex_convexHull ℝ _

/-- The "bad" event on the rational skeleton of a pair of paths: small oscillation of `x` on
`[a, c]`, order gaps of size `2η` along `D` at time `a`, and a difference quotient of `P` outside
`KD b D`. -/
def Bad (b : Fin N → ℝ) (a c η : ℚ) (D : Finset (Fin N × Fin N)) (xq Pq : ℚ → Fin N → ℝ) :
    Prop :=
  0 ≤ a ∧ a < c ∧
    (∃ η' : ℚ, η' < η ∧ ∀ q : {q : ℚ // a ≤ q ∧ q ≤ c}, ∀ i, |xq q.1 i - xq a i| ≤ η') ∧
    (∀ p : D, xq a p.1.1 + 2 * η < xq a p.1.2) ∧
    ((c - a : ℝ)⁻¹ • (Pq c - Pq a)) ∉ KD b D

theorem bad_congr {b : Fin N → ℝ} {a c η : ℚ} {D : Finset (Fin N × Fin N)}
    {xq Pq xq' Pq' : ℚ → Fin N → ℝ} (hx : ∀ q : ℚ, 0 ≤ q → xq q = xq' q)
    (hP : ∀ q : ℚ, 0 ≤ q → Pq q = Pq' q) (h : Bad b a c η D xq Pq) :
    Bad b a c η D xq' Pq' := by
  obtain ⟨ha, hac, ⟨η', h1, h2⟩, h3, h4⟩ := h
  have hc : 0 ≤ c := ha.trans hac.le
  refine ⟨ha, hac, ⟨η', h1, fun q i => ?_⟩, fun p => ?_, ?_⟩
  · rw [← hx q.1 (ha.trans q.2.1), ← hx a ha]; exact h2 q i
  · rw [← hx a ha]; exact h3 p
  · rw [← hP a ha, ← hP c hc]; exact h4

/-- Rational skeleta of the `X`- and `P`-blocks of a path. -/
noncomputable def xQ (f : Path N) (q : ℚ) : Fin N → ℝ := xp (f (tq q))
noncomputable def PQ (f : Path N) (q : ℚ) : Fin N → ℝ := pp (f (tq q))

open Classical in
/-- Indicator of the bad event, as a path functional. -/
noncomputable def ΦB (b : Fin N → ℝ) (a c η : ℚ) (D : Finset (Fin N × Fin N)) (f : Path N) : ℝ :=
  if Bad b a c η D (xQ f) (PQ f) then 1 else 0

theorem bad_meas (b : Fin N → ℝ) (a c η : ℚ) (D : Finset (Fin N × Fin N)) :
    MeasurableSet {f : Path N | Bad b a c η D (xQ f) (PQ f)} := by
  have hx : ∀ (q : ℚ) (i : Fin N), Measurable (fun f : Path N => xQ f q i) :=
    fun q i => coord_meas _ xp_meas (tq q) i
  have hP : ∀ q : ℚ, Measurable (fun f : Path N => PQ f q) :=
    fun q => pp_meas.comp (measurable_pi_apply (tq q))
  refine Measurable.setOf ?_
  unfold Bad
  refine measurable_const.and (measurable_const.and (Measurable.and ?_ (Measurable.and ?_ ?_)))
  · refine Measurable.exists fun η' => measurable_const.and
      (Measurable.forall fun q => Measurable.forall fun i => ?_)
    exact (measurableSet_le (((hx q.1 i).sub (hx a i)).abs) measurable_const).mem
  · exact Measurable.forall fun p =>
      (measurableSet_lt ((hx a p.1.1).add measurable_const) (hx a p.1.2)).mem
  · have hm : Measurable (fun f : Path N => ((c - a : ℝ)⁻¹ • (PQ f c - PQ f a))) :=
      measurable_pi_lambda _ fun i => measurable_const.mul
        (((measurable_pi_apply i).comp (hP c)).sub ((measurable_pi_apply i).comp (hP a)))
    exact (hm (KD_closed b D).isOpen_compl.measurableSet).mem

theorem ΦB_meas (b : Fin N → ℝ) (a c η : ℚ) (D : Finset (Fin N × Fin N)) :
    Measurable (ΦB (N := N) b a c η D) := by
  classical
  unfold ΦB
  exact Measurable.ite (bad_meas b a c η D) measurable_const measurable_const

/-- The bad event is open for locally uniform convergence. -/
theorem bad_open (b : Fin N → ℝ) (a c η : ℚ) (D : Finset (Fin N × Fin N))
    {f : ℕ → ℝ → Fin (N + N + N + N + N) → ℝ} {g : ℝ → Fin (N + N + N + N + N) → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0))
    (hg : Bad b a c η D (xQ fun t => g t) (PQ fun t => g t)) :
    ∀ᶠ k in atTop, Bad b a c η D (xQ fun t => f k t) (PQ fun t => f k t) := by
  obtain ⟨ha, hac, ⟨η', h1, h2⟩, h3, h4⟩ := hg
  have hc : 0 ≤ c := ha.trans hac.le
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  -- oscillation
  have hosc : ∀ᶠ k in atTop, ∀ q : {q : ℚ // a ≤ q ∧ q ≤ c}, ∀ i,
      |xQ (fun t => f k t) q.1 i - xQ (fun t => f k t) a i| ≤ ((η' + η) / 2 : ℚ) := by
    have hε : (0 : ℝ) < ((η - η') / 4 : ℚ) := by
      have : (0 : ℚ) < (η - η') / 4 := by linarith
      exact_mod_cast this
    filter_upwards [unif_of_supDist (h c hc') hε] with k hk q i
    obtain ⟨j, hj⟩ := xp_c (N := N) i
    have hq0 : (0 : ℝ) ≤ q.1 := by exact_mod_cast ha.trans q.2.1
    have hqc : (q.1 : ℝ) ≤ c := by exact_mod_cast q.2.2
    have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hac' : (a : ℝ) ≤ c := by exact_mod_cast hac.le
    have e1 := hk ((tq q.1 : ℝ≥0) : ℝ) ⟨(tq q.1).2, by rw [tq_coe (ha.trans q.2.1)]; exact hqc⟩ j
    have e2 := hk ((tq a : ℝ≥0) : ℝ) ⟨(tq a).2, by rw [tq_coe ha]; exact hac'⟩ j
    have e3 := h2 q i
    simp only [xQ, hj] at e3 ⊢
    rw [abs_lt] at e1 e2
    rw [abs_le] at e3 ⊢
    push_cast at e1 e2 e3 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  -- gaps
  have hgap : ∀ᶠ k in atTop, ∀ p : D,
      xQ (fun t => f k t) a p.1.1 + 2 * η < xQ (fun t => f k t) a p.1.2 := by
    refine eventually_all.2 fun p => ?_
    have t1 := proj_tendsto _ xp_c h (tq a) p.1.1
    have t2 := proj_tendsto _ xp_c h (tq a) p.1.2
    have := (t2.sub (t1.add_const (2 * (η : ℝ)))).eventually (lt_mem_nhds (sub_pos.2 (h3 p)))
    filter_upwards [this] with k hk
    simp only [xQ]
    linarith
  -- slope
  have hsl : ∀ᶠ k in atTop, ((c - a : ℝ)⁻¹ • (PQ (fun t => f k t) c - PQ (fun t => f k t) a))
      ∉ KD b D := by
    have hT : Tendsto (fun k => ((c - a : ℝ)⁻¹ • (PQ (fun t => f k t) c - PQ (fun t => f k t) a)))
        atTop (𝓝 ((c - a : ℝ)⁻¹ • (PQ (fun t => g t) c - PQ (fun t => g t) a))) := by
      refine Tendsto.const_smul ?_ _
      refine tendsto_pi_nhds.2 fun i => ?_
      exact (proj_tendsto _ pp_c h (tq c) i).sub (proj_tendsto _ pp_c h (tq a) i)
    exact hT.eventually ((KD_closed b D).isOpen_compl.mem_nhds h4)
  filter_upwards [hosc, hgap, hsl] with k k1 k2 k3
  refine ⟨ha, hac, ⟨(η' + η) / 2, by linarith, k1⟩, k2, k3⟩

theorem ΦB_closed (b : Fin N → ℝ) (a c η : ℚ) (D : Finset (Fin N × Fin N))
    (f : ℕ → ℝ → Fin (N + N + N + N + N) → ℝ) (g : ℝ → Fin (N + N + N + N + N) → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0))
    (hk : Tendsto (fun k => ΦB b a c η D (fun t => f k t)) atTop (𝓝 0)) :
    ΦB b a c η D (fun t => g t) = 0 := by
  classical
  unfold ΦB at hk ⊢
  by_cases hg : Bad b a c η D (xQ fun t => g t) (PQ fun t => g t)
  · exfalso
    have hev := bad_open b a c η D h hg
    have h1 : Tendsto (fun k => (if Bad b a c η D (xQ fun t => f k t) (PQ fun t => f k t)
        then (1 : ℝ) else 0)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hev.mono fun k hk => by simp only [if_pos hk])
    exact one_ne_zero (tendsto_nhds_unique h1 hk)
  · rw [if_neg hg]

/-! ### The prelimit processes never realise the bad event -/

theorem not_bad_prelimit {Ω : Type*} [MeasurableSpace Ω] {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (a c η : ℚ) (D : Finset (Fin N × Fin N)) :
    ¬ Bad (driftB H) a c η D (fun q => Xhat S n ω q) (fun q => PhatSharp H n ω q) := by
  rintro ⟨ha, hac, ⟨η', hη', hosc⟩, hgap, hsl⟩
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hac' : (a : ℝ) < c := by exact_mod_cast hac
  have hηη : (η' : ℝ) < η := by exact_mod_cast hη'
  have hoscR : ∀ u ∈ Set.Ioo (a : ℝ) c, ∀ i, |Xhat S n ω u i - Xhat S n ω a i| ≤ η' := by
    intro u hu i
    have hu0 : 0 ≤ u := ha0.trans hu.1.le
    obtain ⟨r, -, hr, hrt⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt
      (fun _ _ h => Rat.cast_le.2 h) hu.2
    have hcw : ContinuousWithinAt (fun t => Xhat S n ω t i) (Set.Ici u) u := by
      simp only [Xhat]; exact ((S.X_cadlag n i ω).1 u hu0).div_const _
    have hT : Tendsto (fun k => Xhat S n ω (r k) i) atTop (𝓝 (Xhat S n ω u i)) :=
      hcw.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hrt, Eventually.of_forall fun k => Set.mem_Ici.2 (hr k).1.le⟩)
    refine le_of_tendsto ((hT.sub_const _).abs) (Eventually.of_forall fun k => ?_)
    have hk1 : a ≤ r k := (Rat.cast_lt.1 (hu.1.trans (hr k).1)).le
    have hk2 : r k ≤ c := (Rat.cast_lt.1 (hr k).2).le
    exact hosc ⟨r k, hk1, hk2⟩ i
  set w : ℝ → Fin N → ℝ := fun u i => H.lam0 * S.p (rank (fun j => S.X n j ω u) i) with hw
  have hmem : ∀ u ∈ Set.Ioo (a : ℝ) c, w u ∈ KD (driftB H) D := by
    intro u hu
    refine subset_convexHull ℝ _ ⟨Equiv.ofBijective (rank (fun j => S.X n j ω u))
      (Finite.injective_iff_bijective.1 (rank_inj _)), fun p hp => ?_, rfl⟩
    simp only [Equiv.ofBijective_apply]
    refine rank_lt _ _ _ (Or.inl ?_)
    have g : Xhat S n ω a p.1 + 2 * η < Xhat S n ω a p.2 := hgap ⟨p, hp⟩
    have o1 := hoscR u hu p.1
    have o2 := hoscR u hu p.2
    have hlt : Xhat S n ω u p.1 < Xhat S n ω u p.2 := by
      rw [abs_le] at o1 o2
      linarith [o1.1, o1.2, o2.1, o2.2]
    simp only [Xhat] at hlt
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (n : ℝ)) with h0 | h0
    · rw [← h0, div_zero, div_zero] at hlt; exact absurd hlt (lt_irrefl _)
    · exact (div_lt_div_iff_of_pos_right h0).1 hlt
  have hInt : ∀ i, IntegrableOn (fun u => w u i) (Set.Ioc (a : ℝ) c) := fun i =>
    (pint S n ω i a c ha0 (ha0.trans hac'.le)).1.const_mul H.lam0
  have hInt' : IntegrableOn w (Set.Ioc (a : ℝ) c) := Integrable.of_eval hInt
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc (a : ℝ) c)), w u ∈ KD (driftB H) D := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hmem)
  have hav := (KD_convex (driftB H) D).set_average_mem (KD_closed _ D) (μ := volume)
    (t := Set.Ioc (a : ℝ) c)
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne')
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hae hInt'
  apply hsl
  convert hav using 1
  ext i
  rw [setAverage_eq, Real.volume_real_Ioc_of_le hac'.le, Pi.smul_apply, Pi.smul_apply,
    eval_integral hInt, Pi.sub_apply]
  congr 1
  simp only [PhatSharp, hw]
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left
    (pint S n ω i 0 c le_rfl (ha0.trans hac'.le)) (pint S n ω i 0 a le_rfl ha0),
    intervalIntegral.integral_of_le hac'.le, integral_const_mul]

/-! ### Deterministic limit argument -/

theorem limit_mem (b : Fin N → ℝ) (x Pl : ℝ → Fin N → ℝ)
    (hx : ∀ i, ContinuousOn (fun t => x t i) (Set.Ici 0))
    (hP : ∀ i, ContinuousOn (fun t => Pl t i) (Set.Ici 0))
    (hgood : ∀ (a c η : ℚ) (D : Finset (Fin N × Fin N)),
      ¬ Bad b a c η D (fun q => x q) (fun q => Pl q))
    {s : ℝ} (hs : 0 ≤ s) {v : Fin N → ℝ}
    (hv : ∀ i, HasDerivWithinAt (fun t => Pl t i) (v i) (Set.Ioi s) s) :
    v ∈ driftSet b (x s) := by
  classical
  set D : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => x s p.1 < x s p.2) with hD
  have hK : KD b D = driftSet b (x s) := by
    unfold KD driftSet
    congr 2
    ext π
    simp only [permD, permSet, hD, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Prod.forall]
  rw [← hK]
  obtain ⟨ε, hgap, hε⟩ : ∃ ε : ℝ, (∀ i j, x s i < x s j → x s i + 4 * ε < x s j) ∧ 0 < ε := by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i j, x s i < x s j → x s i + 4 * ε < x s j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases h : x s i < x s j
      · have ht : Tendsto (fun ε : ℝ => x s i + 4 * ε) (𝓝 0) (𝓝 (x s i + 4 * 0)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
        rw [mul_zero, add_zero] at ht
        exact (ht.eventually (gt_mem_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
    have hev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, x s i < x s j → x s i + 4 * ε < x s j :=
      nhdsWithin_le_nhds hev
    exact (hev'.and self_mem_nhdsWithin).exists
  obtain ⟨η, hη0, hηε⟩ := exists_rat_btwn hε
  have hη0' : (0 : ℚ) < η := by exact_mod_cast hη0
  have hgapη : ∀ i j, x s i < x s j → x s i + 4 * η < x s j := fun i j h => by
    have := hgap i j h; linarith
  obtain ⟨δ0, hδ0, hcont⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧
      ∀ θ ∈ Set.Icc s (s + δ0), ∀ i, |x θ i - x s i| < (η : ℝ) / 4 := by
    have hev : ∀ᶠ θ in 𝓝[≥] s, ∀ i, |x θ i - x s i| < (η : ℝ) / 4 := by
      refine eventually_all.2 fun i => ?_
      have hc : ContinuousWithinAt (fun t => x t i) (Set.Ici s) s :=
        ((hx i).continuousWithinAt (Set.mem_Ici.2 hs)).mono (Set.Ici_subset_Ici.2 hs)
      have h2 := (hc.tendsto.sub_const (x s i)).abs
      simp only [sub_self, abs_zero] at h2
      exact h2.eventually (gt_mem_nhds (by positivity))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    refine ⟨(u - s) / 2, by linarith [Set.mem_Ioi.1 hu], fun θ hθ => hsub ⟨hθ.1, ?_⟩⟩
    linarith [Set.mem_Ioi.1 hu, hθ.2]
  have hquot : ∀ a c : ℚ, s < (a : ℝ) → (a : ℝ) < c → (c : ℝ) ≤ s + δ0 →
      ((c - a : ℝ)⁻¹ • (Pl c - Pl a)) ∈ KD b D := by
    intro a c hsa hac hc
    by_contra hn
    have ha0 : (0 : ℝ) ≤ a := hs.trans hsa.le
    have ea : ∀ i, |x a i - x s i| < (η : ℝ) / 4 := hcont a ⟨hsa.le, by linarith⟩
    refine hgood a c η D ⟨by exact_mod_cast ha0, by exact_mod_cast hac,
      ⟨η / 2, by linarith, fun q i => ?_⟩, fun p => ?_, hn⟩
    · have q1 : (a : ℝ) ≤ q.1 := by exact_mod_cast q.2.1
      have q2 : (q.1 : ℝ) ≤ c := by exact_mod_cast q.2.2
      have e1 := hcont q.1 ⟨by linarith, by linarith⟩ i
      have e2 := ea i
      rw [abs_lt] at e1 e2
      show |x q.1 i - x a i| ≤ ((η / 2 : ℚ) : ℝ)
      rw [abs_le]
      push_cast
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    · have hp := (Finset.mem_filter.1 p.2).2
      have g := hgapη _ _ hp
      have e1 := ea p.1.1
      have e2 := ea p.1.2
      rw [abs_lt] at e1 e2
      show x a p.1.1 + 2 * (η : ℝ) < x a p.1.2
      linarith [e1.1, e1.2, e2.1, e2.2]
  have hsl : ∀ t ∈ Set.Ioo s (s + δ0), slope Pl s t ∈ KD b D := by
    intro t ht
    obtain ⟨ra, -, hra, hrat⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt
      (fun _ _ h => Rat.cast_le.2 h) ht.1
    obtain ⟨rc, -, hrc, hrct⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
      (fun _ _ h => Rat.cast_le.2 h) ht.1
    have hev : ∀ᶠ k in atTop, ((ra k : ℚ) : ℝ) < rc k := by
      have h1 := hrat.eventually (gt_mem_nhds (show s < (s + t) / 2 by linarith [ht.1]))
      have h2 := hrct.eventually (lt_mem_nhds (show (s + t) / 2 < t by linarith [ht.1]))
      filter_upwards [h1, h2] with k k1 k2
      simp only [Function.comp_apply] at k1 k2
      linarith
    have hPs : Tendsto (fun k => Pl (ra k)) atTop (𝓝 (Pl s)) := tendsto_pi_nhds.2 fun i =>
      (hP i s hs).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hrat, Eventually.of_forall fun k => Set.mem_Ici.2 (hs.trans (hra k).1.le)⟩)
    have ht0 : 0 ≤ t := hs.trans ht.1.le
    have hPt : Tendsto (fun k => Pl (rc k)) atTop (𝓝 (Pl t)) := tendsto_pi_nhds.2 fun i =>
      (hP i t ht0).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hrct, Eventually.of_forall fun k => Set.mem_Ici.2 (hs.trans (hrc k).1.le)⟩)
    have hT : Tendsto (fun k => ((rc k - ra k : ℝ))⁻¹ • (Pl (rc k) - Pl (ra k))) atTop
        (𝓝 ((t - s)⁻¹ • (Pl t - Pl s))) :=
      ((hrct.sub hrat).inv₀ (sub_ne_zero.2 (ne_of_gt ht.1))).smul (hPt.sub hPs)
    rw [slope_def_module]
    exact (KD_closed b D).mem_of_tendsto hT (hev.mono fun k hk =>
      hquot (ra k) (rc k) (hra k).1 hk (by linarith [(hrc k).2, ht.2]))
  have hβ' : Tendsto (slope Pl s) (𝓝[>] s) (𝓝 v) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).1 (hasDerivWithinAt_pi.2 hv)
  refine (KD_closed b D).mem_of_tendsto hβ' ?_
  filter_upwards [Ioo_mem_nhdsGT (show s < s + δ0 by linarith)] with t ht
  exact hsl t ht

end Aux_RankBasedSDI_k2

open Aux_RankBasedSDI_k2 RankBasedSDI.LoadBalancing in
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
    ∀ᵐ ω ∂P', ∀ s : ℝ, 0 ≤ s → ∀ v : Fin N → ℝ,
      (∀ i : Fin N, HasDerivWithinAt (fun t => Pl ω t i) (v i) (Set.Ioi s) s) →
        v ∈ driftSet (driftB H) (X ω s) := by
  have := S.isProbability
  set Zl : Ω' → ℝ → Fin (N + N + N + N + N) → ℝ := fun ω t => Fin.append (Fin.append
    (Fin.append (Fin.append (X ω t) (L ω t)) (E ω t)) (Sl ω t)) (Pl ω t) with hZl
  have hZx : ∀ ω t, xp (Zl ω t) = X ω t := fun _ _ => xp_app _ _ _ _ _
  have hZp : ∀ ω t, pp (Zl ω t) = Pl ω t := fun _ _ => pp_app _ _ _ _ _
  have hlim' : CouplingConverges S.P P' (fun k ω t => Z5 H (φ k) ω t) Zl := hlim
  have hgood : ∀ (a c η : ℚ) (D : Finset (Fin N × Fin N)),
      ∀ᵐ ω ∂P', ΦB (driftB H) a c η D (fun t => Zl ω t) = 0 := by
    intro a c η D
    refine coupling_null_transfer S.P P' _ Zl hlim' (ΦB (driftB H) a c η D) (ΦB_meas _ a c η D)
      (ΦB_closed _ a c η D) (fun ε hε => ?_)
    refine (prob_of_ae_bound S.P (fun n ω => ΦB (driftB H) a c η D (fun t => Z5 H n ω t))
      (fun _ => 0) tendsto_const_nhds (fun n => Eventually.of_forall fun ω => ?_) ε hε).comp
      hφ.tendsto_atTop
    classical
    have hnb : ¬ Bad (driftB H) a c η D (xQ fun t => Z5 H n ω t) (PQ fun t => Z5 H n ω t) := by
      intro hb
      refine not_bad_prelimit H n ω a c η D (bad_congr (fun q hq => ?_) (fun q hq => ?_) hb)
      · simp only [xQ, Z5_xp, tq_coe hq]
      · simp only [PQ, Z5_pp, tq_coe hq]
    simp only [ΦB, if_neg hnb, abs_zero, le_refl]
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun c => ae_all_iff.2 fun η =>
    ae_all_iff.2 (hgood a c η), hcont] with ω h1 h2 s hs v hv
  refine limit_mem (driftB H) (X ω) (Pl ω) (fun i => (h2 i).1) (fun i => (h2 i).2.2.2.2)
    (fun a c η D hbad => ?_) hs hv
  classical
  have hb : Bad (driftB H) a c η D (xQ fun t => Zl ω t) (PQ fun t => Zl ω t) :=
    bad_congr (fun q hq => by simp only [xQ, hZx, tq_coe hq])
      (fun q hq => by simp only [PQ, hZp, tq_coe hq]) hbad
  have := h1 a c η D
  simp only [ΦB, if_pos hb] at this
  exact one_ne_zero this

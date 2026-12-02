-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.dM1_pseudoMetric
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:18:45.650273+00:00
-- url     : https://prove2.me/submissions/44b167da-9730-4fbf-a9fa-51a74a4719da

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal


open Set Filter Topology



namespace ReflectedRWLDP.SamplePath

/-- Hypotheses on a "clock" `G` (with left limits `Gm`) for building a parametrization. -/
structure GoodClock {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) : Prop where
  Gm0 : Gm 0 = 0
  G0 : 0 ≤ G 0
  grow : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, s ≤ t → G s + (t - s) ≤ G t
  rc : ∀ t ∈ Ico (0:ℝ) T, ContinuousWithinAt G (Ici t) t
  Gm_ge : ∀ t ∈ Ioc (0:ℝ) T, ∀ s ∈ Ico (0:ℝ) t, G s ≤ Gm t
  Gm_approx : ∀ t ∈ Ioc (0:ℝ) T, ∀ ε > 0, ∃ s ∈ Ico (0:ℝ) t, Gm t - ε < G s
  jump_iff : ∀ t ∈ Icc (0:ℝ) T, Gm t < G t ↔ jump ξ t ≠ 0

namespace GoodClock

variable {T : ℝ} {ξ : DPath T} {G Gm : ℝ → ℝ}

/-- The time coordinate of the clock parametrization. -/
noncomputable def tau (T : ℝ) (G : ℝ → ℝ) (σ : ℝ) : ℝ := sInf {t ∈ Icc (0:ℝ) T | σ ≤ G t}

/-- The fraction of the jump at time `tau σ` reached at clock value `σ`. -/
noncomputable def frac (T : ℝ) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (σ - Gm (tau T G σ)) / (G (tau T G σ) - Gm (tau T G σ))

/-- The space coordinate of the clock parametrization. -/
noncomputable def uP {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  leftLim0 ξ (tau T G σ) + frac T G Gm σ * jump ξ (tau T G σ)

lemma Gm_le_G (h : GoodClock ξ G Gm) (hT : 0 ≤ T) : ∀ t ∈ Icc (0:ℝ) T, Gm t ≤ G t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0; rw [h.Gm0]; exact h.G0
  · by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx t ⟨hpos, ht.2⟩ (Gm t - G t) (by linarith)
    have := h.grow s ⟨hs.1, by linarith [hs.2, ht.2]⟩ t ht hs.2.le
    linarith [hs.2]

lemma G_mono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hst : s ≤ t) : G s ≤ G t := by
  have := h.grow s hs t ht hst; linarith

lemma G_strictMono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T)
    (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) : G s < G t := by
  have := h.grow s hs t ht hst.le; linarith

section tau

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma tau_set_nonempty {σ : ℝ} (hσ : σ ≤ G T) : {t ∈ Icc (0:ℝ) T | σ ≤ G t}.Nonempty :=
  ⟨T, ⟨⟨hT, le_rfl⟩, hσ⟩⟩

lemma tau_mem {σ : ℝ} (hσ : σ ≤ G T) : tau T G σ ∈ Icc (0:ℝ) T := by
  have hne := tau_set_nonempty h hT hσ
  have hbdd : BddBelow {t ∈ Icc (0:ℝ) T | σ ≤ G t} := ⟨0, fun x hx => hx.1.1⟩
  constructor
  · exact le_csInf hne (fun x hx => hx.1.1)
  · exact csInf_le hbdd ⟨⟨hT, le_rfl⟩, hσ⟩

lemma tau_le {σ t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hσt : σ ≤ G t) : tau T G σ ≤ t :=
  csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨ht, hσt⟩

lemma G_lt_of_lt_tau {σ s : ℝ} (hσ : σ ≤ G T) (hs : s ∈ Icc (0:ℝ) T) (hlt : s < tau T G σ) :
    G s < σ := by
  by_contra hc
  push Not at hc
  have := tau_le h hT hs hc
  linarith

lemma le_G_tau {σ : ℝ} (hσ : σ ≤ G T) : σ ≤ G (tau T G σ) := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.2 with heq | hlt
  · rw [heq]; exact hσ
  · -- right-continuity of `G` at `tau σ`
    by_contra hc
    push Not at hc
    have hrc := h.rc _ ⟨hmem.1, hlt⟩
    have hev : ∀ᶠ t in 𝓝[Ici (tau T G σ)] (tau T G σ), G t < σ :=
      hrc.eventually (gt_mem_nhds hc)
    rw [Filter.Eventually, mem_nhdsWithin] at hev
    obtain ⟨U, hU, hxU, hUs⟩ := hev
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hxU
    set t0 := tau T G σ
    set t1 := min (t0 + ε / 2) T
    have ht1 : t0 < t1 := lt_min (by linarith) hlt
    have ht1mem : t1 ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], min_le_right _ _⟩
    -- every `t ∈ (t0, t1]` has `G t < σ`
    have hGt1 : G t1 < σ := by
      apply hUs
      refine ⟨hball ?_, ht1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> [linarith; linarith [min_le_left (t0 + ε / 2) T]]
    -- but the infimum is approximated from above
    obtain ⟨t, ⟨htmem, hσt⟩, htlt⟩ := (csInf_lt_iff ⟨0, fun x hx => hx.1.1⟩
      (tau_set_nonempty h hT hσ)).mp (show t0 < t1 from ht1)
    have := G_mono h htmem ht1mem htlt.le
    linarith

lemma Gm_tau_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : Gm (tau T G σ) ≤ σ := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · rw [← h0, h.Gm0]; exact hσ0
  · by_contra hc
    push Not at hc
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx _ ⟨hpos, hmem.2⟩ (Gm (tau T G σ) - σ) (by linarith)
    have := G_lt_of_lt_tau h hT hσ ⟨hs.1, by linarith [hs.2, hmem.2]⟩ hs.2
    linarith

lemma tau_mono {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') : tau T G σ ≤ tau T G σ' :=
  by
  have hmem := tau_mem h hT hσ'
  exact tau_le h hT hmem (le_trans hle (le_G_tau h hT hσ'))

lemma tau_lip {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') :
    tau T G σ' ≤ tau T G σ + (σ' - σ) := by
  have hσ : σ ≤ G T := le_trans hle hσ'
  have hmem := tau_mem h hT hσ
  set t' := tau T G σ + (σ' - σ)
  by_cases ht' : T ≤ t'
  · exact le_trans (tau_mem h hT hσ').2 ht'
  · push Not at ht'
    have ht'mem : t' ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], ht'.le⟩
    apply tau_le h hT ht'mem
    have := h.grow _ hmem t' ht'mem (by linarith)
    have := le_G_tau h hT hσ
    linarith

lemma frac_mem {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : frac T G Gm σ ∈ Icc (0:ℝ) 1 := by
  unfold frac
  have h1 := Gm_tau_le h hT hσ0 hσ
  have h2 := le_G_tau h hT hσ
  rcases eq_or_lt_of_le (Gm_le_G h hT _ (tau_mem h hT hσ)) with heq | hlt
  · rw [heq, sub_self, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]; linarith


end tau

/-- `uP σ` in terms of the clock value: `uP σ = L + (σ - Gm) * c` where `c = jump/(G - Gm)`. -/
lemma uP_eq (σ : ℝ) :
    uP ξ G Gm σ = leftLim0 ξ (tau T G σ) +
      (σ - Gm (tau T G σ)) * (jump ξ (tau T G σ) / (G (tau T G σ) - Gm (tau T G σ))) := by
  unfold uP frac; ring

/-- At the top of the flat piece the space coordinate is `ξ(tau σ)`. -/
lemma xi_eq (hT : 0 ≤ T) (h : GoodClock ξ G Gm) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ξ t = leftLim0 ξ t + (G t - Gm t) * (jump ξ t / (G t - Gm t)) := by
  rcases eq_or_lt_of_le (Gm_le_G h hT t ht) with heq | hlt
  · have hj : jump ξ t = 0 := by
      by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
    rw [heq, sub_self, zero_mul, add_zero]
    have : ξ t = leftLim0 ξ t + jump ξ t := by unfold jump; ring
    rw [this, hj, add_zero]
  · rw [mul_div_cancel₀ _ (by linarith : G t - Gm t ≠ 0)]
    unfold jump; ring

lemma abs_convex_le {a b c e θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (ha : |a - c| ≤ e) (hb : |b - c| ≤ e) :
    |a + θ * (b - a) - c| ≤ e := by
  have : a + θ * (b - a) - c = (1 - θ) * (a - c) + θ * (b - c) := by ring
  rw [this]
  calc |(1 - θ) * (a - c) + θ * (b - c)| ≤ |(1 - θ) * (a - c)| + |θ * (b - c)| := abs_add_le _ _
    _ = (1 - θ) * |a - c| + θ * |b - c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * e + θ * e := by
        gcongr
        · linarith [hθ.2]
        · exact hθ.1
    _ = e := by ring

/-- Right side control of a càdlàg path. -/
lemma right_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ioc t0 T, s < t0 + δ →
      |leftLim0 ξ s - ξ t0| ≤ ε ∧ |ξ s - ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.2 with heq | hlt
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [heq] at hs; exact absurd hs.2 (not_le.mpr hs.1)
  · have hrc := ξ.2.1 t0 ⟨ht0.1, hlt⟩
    rw [Metric.continuousWithinAt_iff] at hrc
    obtain ⟨δ, hδ, hδ'⟩ := hrc ε hε
    have key : ∀ r, t0 ≤ r → r < t0 + δ → |ξ r - ξ t0| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨δ, hδ, fun s hs hsδ => ⟨?_, (key s hs.1.le hsδ).le⟩⟩
    have hs0 : s ≠ 0 := by linarith [hs.1, ht0.1]
    have hspos : 0 < s := by linarith [hs.1, ht0.1]
    unfold leftLim0; rw [if_neg hs0]
    obtain ⟨l, hl⟩ := ξ.2.2.1 s ⟨hspos, hs.2⟩
    rw [leftLim_eq_of_tendsto hl]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (ξ t0 - ε) (ξ t0 + ε) := by
      have : Ioo t0 s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hs.1
      filter_upwards [this] with r hr
      have := key r hr.1.le (by linarith [hr.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hl hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

/-- Left side control of a càdlàg path. -/
lemma left_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ico 0 t0, t0 - δ < s →
      |leftLim0 ξ s - leftLim0 ξ t0| ≤ ε ∧ |ξ s - leftLim0 ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.1 with heq | hpos
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [← heq] at hs; exact absurd hs.2 (not_lt.mpr hs.1)
  · obtain ⟨l, hl⟩ := ξ.2.2.1 t0 ⟨hpos, ht0.2⟩
    have hL : leftLim0 ξ t0 = l := by
      unfold leftLim0; rw [if_neg (ne_of_gt hpos)]; exact leftLim_eq_of_tendsto hl
    rw [hL]
    rw [Metric.tendsto_nhdsWithin_nhds] at hl
    obtain ⟨δ, hδ, hδ'⟩ := hl ε hε
    have key : ∀ r, t0 - δ < r → r < t0 → |ξ r - l| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨min δ t0, lt_min hδ hpos, fun s hs hsδ => ⟨?_, (key s (by linarith [min_le_left δ t0]) hs.2).le⟩⟩
    have hspos : 0 < s := by linarith [min_le_right δ t0]
    unfold leftLim0; rw [if_neg (ne_of_gt hspos)]
    obtain ⟨m, hm⟩ := ξ.2.2.1 s ⟨hspos, by linarith [hs.2, ht0.2]⟩
    rw [leftLim_eq_of_tendsto hm]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (l - ε) (l + ε) := by
      have : Ioo (t0 - min δ t0) s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hsδ
      filter_upwards [this] with r hr
      have := key r (by linarith [hr.1, min_le_left δ t0]) (by linarith [hr.2, hs.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hm hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

section cont

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma uP_mem_seg {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) {c e : ℝ}
    (ha : |leftLim0 ξ (tau T G σ) - c| ≤ e) (hb : |ξ (tau T G σ) - c| ≤ e) :
    |uP ξ G Gm σ - c| ≤ e := by
  unfold uP jump
  exact abs_convex_le (frac_mem h hT hσ0 hσ) ha hb

lemma continuousOn_uP : ContinuousOn (uP ξ G Gm) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set t0 := tau T G σ0 with ht0def
  have ht0 : t0 ∈ Icc 0 T := tau_mem h hT hσ0.2
  set c := jump ξ t0 / (G t0 - Gm t0)
  obtain ⟨δr, hδr, hR⟩ := right_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  obtain ⟨δl, hδl, hL⟩ := left_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  refine ⟨min (min δr δl) (ε / 2 / (|c| + 1)), lt_min (lt_min hδr hδl)
    (div_pos (half_pos hε) (by positivity)), ?_⟩
  intro σ hσ hdist
  rw [Real.dist_eq] at hdist ⊢
  have hd1 : |σ - σ0| < δr := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd2 : |σ - σ0| < δl := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd3 : |σ - σ0| * |c| ≤ ε / 2 := by
    have h3 : |σ - σ0| < ε / 2 / (|c| + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [abs_nonneg (σ - σ0), abs_nonneg c]
  have hu0 : uP ξ G Gm σ0 = leftLim0 ξ t0 + (σ0 - Gm t0) * c := uP_eq σ0
  have hξ0 : ξ t0 = leftLim0 ξ t0 + (G t0 - Gm t0) * c := xi_eq hT h ht0
  set t := tau T G σ with htdef
  have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
  rcases lt_trichotomy t t0 with hlt | heq | hgt
  · -- left case
    have hσσ0 : σ ≤ σ0 := by
      by_contra hc; push Not at hc
      have : t0 ≤ t := tau_mono h hT hσ.2 hc.le
      linarith
    have ht0pos : 0 < t0 := lt_of_le_of_lt ht.1 hlt
    have hσGm : σ ≤ Gm t0 := le_trans (le_G_tau h hT hσ.2) (h.Gm_ge t0 ⟨ht0pos, ht0.2⟩ t ⟨ht.1, hlt⟩)
    have hGmσ0 : Gm t0 ≤ σ0 := Gm_tau_le h hT hσ0.1 hσ0.2
    have hlip : t0 ≤ t + (σ0 - σ) := tau_lip h hT hσ0.2 hσσ0
    have habs : |σ - σ0| = σ0 - σ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    obtain ⟨hA, hB⟩ := hL t ⟨ht.1, hlt⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - leftLim0 ξ t0| ≤ ε / 2 := by
      rw [hu0, add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith)]
      calc (σ0 - Gm t0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - leftLim0 ξ t0| + |uP ξ G Gm σ0 - leftLim0 ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · -- same time
    have hu : uP ξ G Gm σ = leftLim0 ξ t0 + (σ - Gm t0) * c := by rw [uP_eq σ, ← htdef, heq]
    rw [hu, hu0]
    have : leftLim0 ξ t0 + (σ - Gm t0) * c - (leftLim0 ξ t0 + (σ0 - Gm t0) * c)
        = (σ - σ0) * c := by ring
    rw [this, abs_mul]; linarith
  · -- right case
    have hσσ0 : σ0 ≤ σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_mono h hT hσ0.2 hc.le
      linarith
    have hGσ : G t0 < σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_le h hT ht0 hc
      linarith
    have hσ0G : σ0 ≤ G t0 := le_G_tau h hT hσ0.2
    have hlip : t ≤ t0 + (σ - σ0) := tau_lip h hT hσ.2 hσσ0
    have habs : |σ - σ0| = σ - σ0 := abs_of_nonneg (by linarith)
    obtain ⟨hA, hB⟩ := hR t ⟨hgt, ht.2⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - ξ t0| ≤ ε / 2 := by
      rw [hu0, hξ0]
      have : leftLim0 ξ t0 + (σ0 - Gm t0) * c - (leftLim0 ξ t0 + (G t0 - Gm t0) * c)
          = -((G t0 - σ0) * c) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
      calc (G t0 - σ0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - ξ t0| + |uP ξ G Gm σ0 - ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma continuousOn_tau : ContinuousOn (tau T G) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun σ hσ hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rcases le_total σ σ0 with hle | hle
  · have h1 := tau_mono h hT hσ0.2 hle
    have h2 := tau_lip h hT hσ0.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith
  · have h1 := tau_mono h hT hσ.2 hle
    have h2 := tau_lip h hT hσ.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith


lemma Gm_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : 0 ≤ Gm t := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0, h.Gm0]
  · exact le_trans h.G0 (h.Gm_ge t ⟨hpos, ht.2⟩ 0 ⟨le_rfl, hpos⟩)

lemma G_lt_Gm {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) :
    G s < Gm t := by
  have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
  have h1 := G_strictMono h hs ⟨by linarith [hs.1], by linarith [ht.2]⟩
    (show s < (s + t) / 2 by linarith)
  have h2 := h.Gm_ge t ⟨htpos, ht.2⟩ ((s + t) / 2) ⟨by linarith [hs.1], by linarith⟩
  linarith

lemma mem_extGraph {σ : ℝ} (hσ : σ ∈ Icc 0 (G T)) :
    (uP ξ G Gm σ, tau T G σ) ∈ extGraph ξ := by
  refine ⟨tau_mem h hT hσ.2, ?_⟩
  show uP ξ G Gm σ ∈ _
  have hθ := frac_mem h hT hσ.1 hσ.2
  unfold uP jump
  set a := leftLim0 ξ (tau T G σ)
  set b := ξ (tau T G σ)
  set θ := frac T G Gm σ
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    constructor <;> nlinarith [hθ.1, hθ.2]
  · rw [min_eq_right hab, max_eq_left hab]
    constructor <;> nlinarith [hθ.1, hθ.2]

lemma surj_extGraph {q : ℝ × ℝ} (hq : q ∈ extGraph ξ) :
    ∃ σ ∈ Icc 0 (G T), (uP ξ G Gm σ, tau T G σ) = q := by
  obtain ⟨u, t⟩ := q
  obtain ⟨ht, hu⟩ := hq
  simp only at ht hu
  set L := leftLim0 ξ t
  set θ := (u - L) / jump ξ t
  have hGmG := Gm_le_G h hT t ht
  have hjb : jump ξ t = ξ t - L := rfl
  have hθ : θ ∈ Icc (0:ℝ) 1 := by
    rcases eq_or_ne (jump ξ t) 0 with hj | hj
    · simp only [θ, hj, div_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rcases lt_or_gt_of_ne hj with hneg | hpos
      · have hlt : ξ t < L := by linarith
        rw [min_eq_right hlt.le, max_eq_left hlt.le] at hu
        constructor
        · exact div_nonneg_of_nonpos (by linarith [hu.2]) hneg.le
        · rw [div_le_one_of_neg hneg]; linarith [hu.1]
      · have hlt : L < ξ t := by linarith
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hu
        constructor
        · exact div_nonneg (by linarith [hu.1]) hpos.le
        · rw [div_le_one hpos]; linarith [hu.2]
  set σ := Gm t + (G t - Gm t) * θ with hσdef
  have hσ1 : Gm t ≤ σ := by nlinarith [hθ.1]
  have hσ2 : σ ≤ G t := by nlinarith [hθ.2]
  have hσmem : σ ∈ Icc 0 (G T) :=
    ⟨le_trans (Gm_nonneg h hT ht) hσ1, le_trans hσ2 (G_mono h ht ⟨hT, le_rfl⟩ ht.2)⟩
  have htau : tau T G σ = t := by
    apply le_antisymm (tau_le h hT ht hσ2)
    by_contra hc
    push Not at hc
    have hm := tau_mem h hT hσmem.2
    have h1 := G_lt_Gm h hT hm ht hc
    have h2 := le_G_tau h hT hσmem.2
    linarith
  refine ⟨σ, hσmem, ?_⟩
  have hu' : uP ξ G Gm σ = u := by
    unfold uP frac
    rw [htau]
    rcases eq_or_lt_of_le hGmG with heq | hlt
    · have hj : jump ξ t = 0 := by
        by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
      have hξL : ξ t = L := by linarith
      rw [hξL, min_self, max_self] at hu
      rw [hj, mul_zero, add_zero]; exact le_antisymm hu.1 hu.2
    · have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hlt
      have : (σ - Gm t) / (G t - Gm t) = θ := by
        rw [hσdef]; field_simp; ring
      rw [this]
      simp only [θ]
      field_simp
      ring
  rw [hu', htau]

lemma strict {σ σ' : ℝ} (hσ : σ ∈ Icc 0 (G T)) (hσ' : σ' ∈ Icc 0 (G T)) (hlt : σ < σ') :
    graphLT ξ (uP ξ G Gm σ, tau T G σ) (uP ξ G Gm σ', tau T G σ') := by
  have hmono := tau_mono h hT hσ'.2 hlt.le
  rcases eq_or_lt_of_le hmono with heq | hlt'
  · right
    refine ⟨heq, ?_⟩
    simp only
    set t := tau T G σ
    have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
    have hGmσ : Gm t ≤ σ := Gm_tau_le h hT hσ.1 hσ.2
    have hσ'G : σ' ≤ G t := by rw [heq]; exact le_G_tau h hT hσ'.2
    have hGG : Gm t < G t := by linarith
    have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hGG
    have e1 : leftLim0 ξ t - uP ξ G Gm σ = -(frac T G Gm σ * jump ξ t) := by unfold uP; ring
    have e2 : leftLim0 ξ t - uP ξ G Gm σ' = -(frac T G Gm σ' * jump ξ t) := by
      unfold uP; rw [← heq]; ring
    rw [← heq, e1, e2, abs_neg, abs_neg, abs_mul, abs_mul]
    have hf1 := frac_mem h hT hσ.1 hσ.2
    have hf2 := frac_mem h hT hσ'.1 hσ'.2
    rw [abs_of_nonneg hf1.1, abs_of_nonneg hf2.1]
    apply mul_lt_mul_of_pos_right _ (abs_pos.mpr hj)
    unfold frac
    rw [← heq]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · left; exact hlt'

end cont

/-- The rescaled clock parametrization on `[0,T]`. -/
noncomputable def Pu {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (s : ℝ) : ℝ :=
  uP ξ G Gm (s * (G T / T))

/-- The rescaled clock parametrization on `[0,T]` (time coordinate). -/
noncomputable def Pt (T : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ := tau T G (s * (G T / T))

lemma clock_param (h : GoodClock ξ G Gm) (hT : 0 < T) :
    IsParam ξ (Pu ξ G Gm) (Pt T G) ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
  have hGT : T ≤ G T := by
    have := h.grow 0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩ hT.le
    linarith [h.G0]
  have hc : 0 < G T / T := div_pos (by linarith) hT
  have hmaps : MapsTo (fun s => s * (G T / T)) (Icc 0 T) (Icc 0 (G T)) := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc.le, ?_⟩
    calc s * (G T / T) ≤ T * (G T / T) := mul_le_mul_of_nonneg_right hs.2 hc.le
      _ = G T := by field_simp
  have hcont : Continuous (fun s : ℝ => s * (G T / T)) := continuous_id.mul continuous_const
  have hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    exact strict h hT.le (hmaps hs₁) (hmaps hs₂) (mul_lt_mul_of_pos_right hlt hc)
  refine ⟨⟨(continuousOn_uP h hT.le).comp hcont.continuousOn hmaps,
    (continuousOn_tau h hT.le).comp hcont.continuousOn hmaps, ?_, ?_⟩, hstrict⟩
  · apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact mem_extGraph h hT.le (hmaps hs)
    · intro q hq
      obtain ⟨σ, hσ, hσq⟩ := surj_extGraph h hT.le hq
      refine ⟨σ / (G T / T), ⟨div_nonneg hσ.1 hc.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hc]
        calc σ ≤ G T := hσ.2
          _ = T * (G T / T) := by field_simp
      · simp only [Pu, Pt]
        rw [div_mul_cancel₀ _ hc.ne']
        exact hσq
  · intro s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · left; rw [heq]
    · right; exact hstrict s₁ hs₁ s₂ hs₂ hlt

end GoodClock

end ReflectedRWLDP.SamplePath



namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

lemma graphLT_irrefl (ξ : DPath T) (q : ℝ × ℝ) : ¬ graphLT ξ q q := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma graphLT_trans (ξ : DPath T) {a b c : ℝ × ℝ} (hab : graphLT ξ a b) (hbc : graphLT ξ b c) :
    graphLT ξ a c := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, by rw [h1] at h1' ⊢; rw [h2] at h1' ⊢; exact h1'.trans (h2 ▸ h2')⟩

lemma graphLE_not_LT (ξ : DPath T) {a b : ℝ × ℝ} (hab : graphLE ξ a b) (hba : graphLT ξ b a) :
    False := by
  rcases hab with rfl | hab
  · exact graphLT_irrefl ξ a hba
  · exact graphLT_irrefl ξ a (graphLT_trans ξ hab hba)

/-- A continuous nondecreasing self-map of `[0,T]` fixing the endpoints. -/
structure IsReparam (T : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 T)
  mono : MonotoneOn f (Icc 0 T)
  zero : f 0 = 0
  top : f T = T

lemma IsReparam.mapsTo {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    MapsTo f (Icc 0 T) (Icc 0 T) := by
  intro s hs
  constructor
  · rw [← hf.zero]; exact hf.mono ⟨le_rfl, hT⟩ hs hs.1
  · rw [← hf.top]; exact hf.mono hs ⟨hT, le_rfl⟩ hs.2

lemma IsReparam.image_eq {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    f '' Icc 0 T = Icc 0 T := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩; exact hf.mapsTo hT hs
  · have := intermediate_value_Icc hT hf.cont
    rwa [hf.zero, hf.top] at this

/-- Precomposing a parametrization with a reparametrization gives a parametrization. -/
lemma IsParam.comp {ξ : DPath T} {u t f : ℝ → ℝ} (hp : IsParam ξ u t) (hf : IsReparam T f)
    (hT : 0 ≤ T) : IsParam ξ (u ∘ f) (t ∘ f) := by
  obtain ⟨hu, ht, him, hmono⟩ := hp
  refine ⟨hu.comp hf.cont (hf.mapsTo hT), ht.comp hf.cont (hf.mapsTo hT), ?_, ?_⟩
  · rw [← him]; conv_rhs => rw [← hf.image_eq hT]
    rw [image_image]; rfl
  · intro s₁ hs₁ s₂ hs₂ hle
    exact hmono _ (hf.mapsTo hT hs₁) _ (hf.mapsTo hT hs₂) (hf.mono hs₁ hs₂ hle)

lemma supDist_comp_le {f u v : ℝ → ℝ} (hf : MapsTo f (Icc 0 T) (Icc 0 T)) :
    supDist T (u ∘ f) (v ∘ f) ≤ supDist T u v := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  exact le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |u s - v s|) (f s) (hf hs)

lemma supDist_triangle (f g k : ℝ → ℝ) :
    supDist T f k ≤ supDist T f g + supDist T g k := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  calc ENNReal.ofReal |f s - k s| ≤ ENNReal.ofReal |f s - g s| + ENNReal.ofReal |g s - k s| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ _ := add_le_add
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |f s - g s|) s hs)
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |g s - k s|) s hs)

lemma supDist_congr {f f' g g' : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) T, f s = f' s)
    (hg : ∀ s ∈ Icc (0:ℝ) T, g s = g' s) : supDist T f g = supDist T f' g' := by
  unfold supDist
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  rw [hf s hs, hg s hs]

lemma supDist_self (f : ℝ → ℝ) : supDist T f f = 0 := by
  unfold supDist; simp

/-- Factorization of any parametrization through a strictly increasing one. -/
lemma factor_through {ζ : DPath T} (hT : 0 < T) {Pu Pt : ℝ → ℝ} (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂))
    {v r : ℝ → ℝ} (hp : IsParam ζ v r) :
    ∃ f : ℝ → ℝ, IsReparam T f ∧ ∀ s ∈ Icc (0:ℝ) T, v s = Pu (f s) ∧ r s = Pt (f s) := by
  have hinj : ∀ σ₁ ∈ Icc (0:ℝ) T, ∀ σ₂ ∈ Icc (0:ℝ) T,
      (Pu σ₁, Pt σ₁) = (Pu σ₂, Pt σ₂) → σ₁ = σ₂ := by
    intro σ₁ h₁ σ₂ h₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hstrict σ₁ h₁ σ₂ h₂ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
    · have := hstrict σ₂ h₂ σ₁ h₁ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
  -- every point of `p` is hit by `P`
  have hex : ∀ s ∈ Icc (0:ℝ) T, ∃ σ ∈ Icc (0:ℝ) T, (Pu σ, Pt σ) = (v s, r s) := by
    intro s hs
    have : (v s, r s) ∈ extGraph ζ := by rw [← hp.2.2.1]; exact ⟨s, hs, rfl⟩
    rw [← hP.2.2.1] at this
    obtain ⟨σ, hσ, he⟩ := this
    exact ⟨σ, hσ, he⟩
  classical
  let f : ℝ → ℝ := fun s => if hs : s ∈ Icc (0:ℝ) T then (hex s hs).choose else 0
  have hfmem : ∀ s ∈ Icc (0:ℝ) T, f s ∈ Icc (0:ℝ) T := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.1
  have hfeq : ∀ s ∈ Icc (0:ℝ) T, (Pu (f s), Pt (f s)) = (v s, r s) := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.2
  have hsurj : ∀ σ ∈ Icc (0:ℝ) T, ∃ s ∈ Icc (0:ℝ) T, f s = σ := by
    intro σ hσ
    have : (Pu σ, Pt σ) ∈ extGraph ζ := by rw [← hP.2.2.1]; exact ⟨σ, hσ, rfl⟩
    rw [← hp.2.2.1] at this
    obtain ⟨s, hs, he⟩ := this
    exact ⟨s, hs, hinj _ (hfmem s hs) _ hσ (by rw [hfeq s hs]; exact he)⟩
  have hmono : MonotoneOn f (Icc 0 T) := by
    intro s₁ hs₁ s₂ hs₂ hle
    by_contra hc
    push Not at hc
    have h1 := hstrict _ (hfmem s₂ hs₂) _ (hfmem s₁ hs₁) hc
    rw [hfeq s₁ hs₁, hfeq s₂ hs₂] at h1
    exact graphLE_not_LT ζ (hp.2.2.2 s₁ hs₁ s₂ hs₂ hle) h1
  have hT0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  have hzero : f 0 = 0 := by
    obtain ⟨s, hs, hfs⟩ := hsurj 0 hT0
    have := hmono hT0 hs hs.1
    exact le_antisymm (hfs ▸ this) (hfmem 0 hT0).1
  have htop : f T = T := by
    obtain ⟨s, hs, hfs⟩ := hsurj T hTT
    have := hmono hs hTT hs.2
    exact le_antisymm (hfmem T hTT).2 (hfs ▸ this)
  -- continuity via the closed embedding `P|[0,T]`
  have hcont : ContinuousOn f (Icc 0 T) := by
    let K := Icc (0:ℝ) T
    let e : K → ℝ × ℝ := fun σ => (Pu σ, Pt σ)
    have he : Continuous e :=
      (hP.1.prodMk hP.2.1).restrict
    have heinj : Function.Injective e := fun a b hab => Subtype.ext (hinj a a.2 b b.2 hab)
    have hemb := he.isClosedEmbedding heinj
    let g : K → K := fun s => ⟨f s, hfmem s s.2⟩
    have hg : Continuous g := by
      rw [hemb.isInducing.continuous_iff]
      have : e ∘ g = fun s : K => (v s, r s) := by
        funext s; exact hfeq s s.2
      rw [this]
      exact (hp.1.prodMk hp.2.1).restrict
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_subtype_val.comp hg
  refine ⟨f, ⟨hcont, hmono, hzero, htop⟩, fun s hs => ?_⟩
  have := hfeq s hs
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

section matching

variable {f f' : ℝ → ℝ}

/-- The matching set at level `y`. -/
def matchSet (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {s ∈ Icc (max 0 (y - T)) (min T y) | f s ≤ f' (y - s)}

/-- The matching function `μ(y) = sup A_y`. -/
noncomputable def mu (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : ℝ := sSup (matchSet T f f' y)

variable (hT : 0 < T) (hf : IsReparam T f) (hf' : IsReparam T f')
include hT hf hf'

lemma lo_mem {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : max 0 (y - T) ∈ matchSet T f f' y := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  refine ⟨⟨le_rfl, max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))⟩, ?_⟩
  rcases le_total y T with hyT | hyT
  · rw [max_eq_left (by linarith), sub_zero, hf.zero]
    exact (hmf' ⟨hy.1, hyT⟩).1
  · rw [max_eq_right (by linarith), show y - (y - T) = T by ring, hf'.top]
    exact (hmf ⟨by linarith, by linarith [hy.2]⟩).2

lemma mu_mem_Icc {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) :
    mu T f f' y ∈ Icc (max 0 (y - T)) (min T y) := by
  have hne : (matchSet T f f' y).Nonempty := ⟨_, lo_mem hT hf hf' hy⟩
  constructor
  · exact le_csSup ⟨min T y, fun x hx => hx.1.2⟩ (lo_mem hT hf hf' hy)
  · exact csSup_le hne (fun x hx => hx.1.2)

lemma mu_ge {y s : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hs : s ∈ matchSet T f f' y) :
    s ≤ mu T f f' y :=
  le_csSup ⟨min T y, fun x hx => hx.1.2⟩ hs

lemma mu_eq {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : f (mu T f f' y) = f' (y - mu T f f' y) := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  set a := max 0 (y - T)
  set b := min T y
  have hab : a ≤ b := max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))
  have hsub : ∀ s ∈ Icc a b, s ∈ Icc 0 T ∧ y - s ∈ Icc 0 T := by
    intro s hs
    refine ⟨⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩,
      ⟨by linarith [hs.2, min_le_right T y], by linarith [hs.1, le_max_right 0 (y - T)]⟩⟩
  -- `g s = f' (y - s) - f s` is continuous and antitone on `[a,b]`
  set g : ℝ → ℝ := fun s => f' (y - s) - f s
  have hgc : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.sub
    · exact hf'.cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => (hsub s hs).2)
    · exact hf.cont.mono (fun s hs => (hsub s hs).1)
  have hganti : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → g s' ≤ g s := by
    intro s hs s' hs' hle
    have h1 := hf.mono (hsub s hs).1 (hsub s' hs').1 hle
    have h2 := hf'.mono (hsub s' hs').2 (hsub s hs).2 (by linarith)
    simp only [g]; linarith
  have hga : 0 ≤ g a := by
    have := (lo_mem hT hf hf' hy).2; simp only [g]; linarith
  have hgb : g b ≤ 0 := by
    simp only [g]
    rcases le_total T y with hTy | hTy
    · rw [show b = T from min_eq_left hTy, hf.top]
      have hyT : y - T ∈ Icc (0:ℝ) T := ⟨by linarith, by linarith⟩
      have := (hmf' hyT).2; linarith
    · rw [show b = y from min_eq_right hTy, sub_self, hf'.zero]
      have := (hmf ⟨hy.1, hTy⟩).1; linarith
  obtain ⟨c, hc, hgc0⟩ := intermediate_value_Icc' hab hgc ⟨hgb, hga⟩
  have hμ := mu_mem_Icc hT hf hf' hy
  have hcmem : c ∈ matchSet T f f' y := ⟨hc, by simp only [g] at hgc0; linarith⟩
  have hcμ := mu_ge hT hf hf' hy hcmem
  -- `μ` belongs to the (closed) matching set
  have hclosed : IsClosed (matchSet T f f' y) := by
    have : matchSet T f f' y = Icc a b ∩ g ⁻¹' (Ici 0) := by
      ext s; simp only [matchSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, g]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    rw [this]; exact hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hμmem : mu T f f' y ∈ matchSet T f f' y :=
    hclosed.csSup_mem ⟨_, lo_mem hT hf hf' hy⟩ ⟨min T y, fun x hx => hx.1.2⟩
  have h1 := hganti c hc _ hμ hcμ
  have h2 := hμmem.2
  simp only [g] at h1 hgc0
  linarith

lemma mu_mono {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y ≤ mu T f f' y' := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  by_cases hc : y' - T ≤ mu T f f' y
  · apply mu_ge hT hf hf' hy'
    refine ⟨⟨max_le (le_trans (le_max_left _ _) hμ.1) hc,
      le_min (le_trans hμ.2 (min_le_left _ _)) (le_trans hμ.2 (le_trans (min_le_right _ _) hle))⟩, ?_⟩
    have hs : mu T f f' y ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ.1, le_trans hμ.2 (min_le_left _ _)⟩
    rw [mu_eq hT hf hf' hy]
    apply hf'.mono ⟨by linarith [hμ.2, min_le_right T y], by linarith [hμ.1, le_max_right 0 (y - T)]⟩
      ⟨by linarith [hμ.2, min_le_right T y], by linarith⟩ (by linarith)
  · push Not at hc
    linarith [hμ'.1, le_max_right 0 (y' - T)]

lemma mu_lip {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y' ≤ mu T f f' y + (y' - y) := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  set s := mu T f f' y' - (y' - y)
  by_cases hs0 : s < 0
  · linarith [hμ.1, le_max_left 0 (y - T)]
  push Not at hs0
  have hsT : y - T ≤ s := by linarith [hμ'.1, le_max_right 0 (y' - T)]
  have hsb : s ≤ min T y := le_min (by linarith [hμ'.2, min_le_left T y'])
    (by linarith [hμ'.2, min_le_right T y'])
  have hsmem : s ∈ matchSet T f f' y := by
    refine ⟨⟨max_le hs0 hsT, hsb⟩, ?_⟩
    have hμ'01 : mu T f f' y' ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ'.1, le_trans hμ'.2 (min_le_left _ _)⟩
    have h1 := hf.mono ⟨hs0, le_trans hsb (min_le_left _ _)⟩ hμ'01 (by linarith)
    have h2 := mu_eq hT hf hf' hy'
    have : y - s = y' - mu T f f' y' := by ring
    rw [this]; linarith
  have := mu_ge hT hf hf' hy hsmem
  linarith

/-- Two reparametrizations can be matched by two further reparametrizations. -/
lemma match_reparam :
    ∃ l₁ l₂ : ℝ → ℝ, IsReparam T l₁ ∧ IsReparam T l₂ ∧
      ∀ x ∈ Icc (0:ℝ) T, f (l₁ x) = f' (l₂ x) := by
  have h2 : ∀ x ∈ Icc (0:ℝ) T, 2 * x ∈ Icc 0 (2 * T) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlipabs : ∀ x ∈ Icc (0:ℝ) T, ∀ x' ∈ Icc (0:ℝ) T,
      |mu T f f' (2 * x') - mu T f f' (2 * x)| ≤ 2 * |x' - x| := by
    intro x hx x' hx'
    rcases le_total x x' with hle | hle
    · have a1 := mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have a1 := mu_mono hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hcont : ContinuousOn (fun x => mu T f f' (2 * x)) (Icc 0 T) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun x' hx' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have := hlipabs x hx x' hx'
    linarith
  have hT0 : (0:ℝ) ∈ Icc 0 (2 * T) := ⟨le_rfl, by linarith⟩
  have h2T : 2 * T ∈ Icc 0 (2 * T) := ⟨by linarith, le_rfl⟩
  have hμ0 : mu T f f' (2 * 0) = 0 := by
    have := mu_mem_Icc hT hf hf' (show 2 * (0:ℝ) ∈ Icc 0 (2 * T) by simpa using hT0)
    have h1 : max 0 (2 * (0:ℝ) - T) = 0 := by rw [max_eq_left]; linarith
    have h2 : min T (2 * (0:ℝ)) = 0 := by rw [min_eq_right] <;> linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  have hμT : mu T f f' (2 * T) = T := by
    have := mu_mem_Icc hT hf hf' h2T
    have h1 : max 0 (2 * T - T) = T := by rw [max_eq_right] <;> linarith
    have h2 : min T (2 * T) = T := by rw [min_eq_left]; linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  refine ⟨fun x => mu T f f' (2 * x), fun x => 2 * x - mu T f f' (2 * x), ⟨hcont, ?_, hμ0, hμT⟩,
    ⟨(continuousOn_const.mul continuousOn_id).sub hcont, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx x' hx' hle
    exact mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
  · intro x hx x' hx' hle
    have := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
    linarith
  · show 2 * 0 - mu T f f' (2 * 0) = 0
    rw [hμ0]; ring
  · show 2 * T - mu T f f' (2 * T) = T
    rw [hμT]; ring
  · intro x hx
    exact mu_eq hT hf hf' (h2 x hx)

end matching

lemma dM1_le_of_param {ξ ζ : DPath T} {u t v r : ℝ → ℝ} (hp : IsParam ξ u t) (hq : IsParam ζ v r) :
    dM1 ξ ζ ≤ supDist T u v + supDist T t r := by
  unfold dM1
  exact iInf_le_of_le u <| iInf_le_of_le t <| iInf_le_of_le v <| iInf_le_of_le r <|
    iInf_le_of_le hp <| iInf_le_of_le hq le_rfl

/-- `d(ξ,ξ) = 0` as soon as `ξ` has a parametrization. -/
lemma dM1_self_of_param {ξ : DPath T} {u t : ℝ → ℝ} (hp : IsParam ξ u t) : dM1 ξ ξ = 0 :=
  le_antisymm (by simpa [supDist_self] using dM1_le_of_param hp hp) (zero_le)

/-- The triangle inequality, as soon as the middle path has a strictly increasing
parametrization. -/
lemma dM1_triangle_of_strict (hT : 0 < T) {ξ ζ η : DPath T} {Pu Pt : ℝ → ℝ}
    (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂)) :
    dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  have core : ∀ u1 t1 v1 r1 v2 r2 w2 q2 : ℝ → ℝ, IsParam ξ u1 t1 → IsParam ζ v1 r1 →
      IsParam ζ v2 r2 → IsParam η w2 q2 →
      dM1 ξ η ≤ (supDist T u1 v1 + supDist T t1 r1) + (supDist T v2 w2 + supDist T r2 q2) := by
    intro u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
    obtain ⟨f1, hf1, hf1e⟩ := factor_through hT hP hstrict hq1
    obtain ⟨f2, hf2, hf2e⟩ := factor_through hT hP hstrict hq2
    obtain ⟨l1, l2, hl1, hl2, hl⟩ := match_reparam hT hf1 hf2
    have hm1 := hl1.mapsTo hT.le
    have hm2 := hl2.mapsTo hT.le
    have hv : ∀ x ∈ Icc (0:ℝ) T, (v1 ∘ l1) x = (v2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).1, (hf2e _ (hm2 hx)).1, hl x hx]
    have hr : ∀ x ∈ Icc (0:ℝ) T, (r1 ∘ l1) x = (r2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).2, (hf2e _ (hm2 hx)).2, hl x hx]
    have hcomp := dM1_le_of_param (hp1.comp hl1 hT.le) (hp2.comp hl2 hT.le)
    have e1 : supDist T (u1 ∘ l1) (w2 ∘ l2) ≤ supDist T u1 v1 + supDist T v2 w2 := by
      calc supDist T (u1 ∘ l1) (w2 ∘ l2)
          ≤ supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v1 ∘ l1) (w2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v2 ∘ l2) (w2 ∘ l2) := by
            rw [supDist_congr hv (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    have e2 : supDist T (t1 ∘ l1) (q2 ∘ l2) ≤ supDist T t1 r1 + supDist T r2 q2 := by
      calc supDist T (t1 ∘ l1) (q2 ∘ l2)
          ≤ supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r1 ∘ l1) (q2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r2 ∘ l2) (q2 ∘ l2) := by
            rw [supDist_congr hr (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    calc dM1 ξ η ≤ _ := hcomp
      _ ≤ (supDist T u1 v1 + supDist T v2 w2) + (supDist T t1 r1 + supDist T r2 q2) :=
          add_le_add e1 e2
      _ = _ := by ring
  unfold dM1
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro v2 r2 w2 q2 hq2 hp2 u1 t1 v1 r1 hp1 hq1
  have := core u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
  unfold dM1 at this
  exact this

end ReflectedRWLDP.SamplePath



namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

/-- Small jumps near any time. -/
lemma jump_small_near (ξ : DPath T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε := by
  obtain ⟨δr, hδr, hR⟩ := GoodClock.right_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  obtain ⟨δl, hδl, hL⟩ := GoodClock.left_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  refine ⟨min δr δl, lt_min hδr hδl, fun s hs hne hd => ?_⟩
  have hd1 : |s - t| < δr := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : |s - t| < δl := lt_of_lt_of_le hd (min_le_right _ _)
  rw [abs_lt] at hd1 hd2
  unfold jump
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨h1, h2⟩ := hL s ⟨hs.1, hlt⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - leftLim0 ξ t| + |leftLim0 ξ s - leftLim0 ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · obtain ⟨h1, h2⟩ := hR s ⟨hgt, hs.2⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - ξ t| + |leftLim0 ξ s - ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma countable_bigJumps (ξ : DPath T) {ε : ℝ} (hε : 0 < ε) :
    {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}.Countable := by
  set S := {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}
  have hδ : ∀ t ∈ S, ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε :=
    fun t ht => jump_small_near ξ ht.1 hε
  choose! δ hδpos hδprop using hδ
  have hq : ∀ t ∈ S, ∃ q : ℚ, t - δ t < q ∧ (q : ℝ) < t := by
    intro t ht
    exact exists_rat_btwn (by linarith [hδpos t ht])
  choose! q hq1 using hq
  refine MapsTo.countable_of_injOn (mapsTo_univ q S) ?_ countable_univ
  intro t ht t' ht' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t' ht' t ht.1 hne (by rw [abs_lt]; constructor <;> linarith [h1.2, h2.1])
    linarith [ht.2]
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t ht t' ht'.1 (Ne.symm hne) (by rw [abs_lt]; constructor <;> linarith [h1.1, h2.2])
    linarith [ht'.2]

lemma countable_jumps (ξ : DPath T) : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}.Countable := by
  have : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0} =
      ⋃ n : ℕ, {t ∈ Icc (0:ℝ) T | 1 / ((n:ℝ) + 1) ≤ |jump ξ t|} := by
    ext t
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨ht, hj⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hj)
      exact ⟨n, ht, hn.le⟩
    · rintro ⟨n, ht, hn⟩
      refine ⟨ht, fun hj => ?_⟩
      rw [hj, abs_zero] at hn
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact countable_iUnion fun n => countable_bigJumps ξ (by positivity)

/-- Summable positive weights on the jump set. -/
lemma exists_weight (ξ : DPath T) :
    ∃ w : ℝ → ℝ, Summable w ∧ (∀ t, 0 ≤ w t) ∧
      ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0) := by
  set J := {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}
  have hJ := countable_jumps ξ
  letI : Encodable J := hJ.toEncodable
  classical
  let w0 : ℝ → ℝ := fun t => if h : t ∈ J then (1 / 2 : ℝ) ^ (Encodable.encode (⟨t, h⟩ : J)) else 0
  refine ⟨J.indicator w0, ?_, ?_, ?_⟩
  · rw [← summable_subtype_iff_indicator]
    have : (w0 ∘ Subtype.val : J → ℝ) = fun j : J => (1 / 2 : ℝ) ^ (Encodable.encode j) := by
      funext j; simp only [Function.comp, w0, dif_pos j.2]
    rw [this]
    exact summable_geometric_two.comp_injective Encodable.encode_injective
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]; positivity
    · rw [indicator_of_notMem h]
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]
      exact ⟨fun _ => h, fun _ => by positivity⟩
    · rw [indicator_of_notMem h]
      exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

/-- The weighted clock `G(t) = t + ∑_{j ≤ t} w(j)`. -/
noncomputable def wClock (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iic t).indicator w j

/-- Its left limit `G(t-) = t + ∑_{j < t} w(j)`. -/
noncomputable def wClockLeft (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iio t).indicator w j

lemma goodClock_of_weight (ξ : DPath T) (hT : 0 < T) {w : ℝ → ℝ} (hw : Summable w)
    (hw0 : ∀ t, 0 ≤ w t) (hwpos : ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0)) :
    GoodClock ξ (wClock w) (wClockLeft w) := by
  have hsum : ∀ A : Set ℝ, Summable (A.indicator w) := fun A => hw.indicator A
  have hind0 : ∀ A : Set ℝ, ∀ j, 0 ≤ A.indicator w j := fun A j => indicator_nonneg (fun j _ => hw0 j) j
  have hmonoind : ∀ A B : Set ℝ, A ⊆ B → ∑' j, A.indicator w j ≤ ∑' j, B.indicator w j :=
    fun A B hAB => (hsum A).tsum_le_tsum (fun j => indicator_le_indicator_of_subset hAB
      (fun j => hw0 j) j) (hsum B)
  have hbound : ∀ A : Set ℝ, ∀ j, ‖A.indicator w j‖ ≤ w j := by
    intro A j
    rw [Real.norm_eq_abs, abs_of_nonneg (hind0 A j)]
    exact indicator_le_self' (fun j _ => hw0 j) j
  -- right-continuity of the sum
  have hrc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[Ici t] t)
      (𝓝 (∑' j, (Iic t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases le_or_gt k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (show k ∈ Iic t from hkt),
        indicator_of_mem (show k ∈ Iic s from le_trans hkt hs)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hkt)] with s hs
      rw [indicator_of_notMem (fun h => (not_le.mpr hkt) (mem_Iic.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr hs) (mem_Iic.mp h))]
  have hlc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[<] t)
      (𝓝 (∑' j, (Iio t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases lt_or_ge k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hkt] with s hs
      rw [indicator_of_mem (show k ∈ Iio t from hkt),
        indicator_of_mem (show k ∈ Iic s from hs.1.le)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_notMem (fun h => (not_lt.mpr hkt) (mem_Iio.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr (lt_of_lt_of_le hs hkt)) (mem_Iic.mp h))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Gm0
    unfold wClockLeft
    rw [zero_add]
    have : ∀ j, (Iio (0:ℝ)).indicator w j = 0 := by
      intro j
      by_cases hj : j < 0
      · rw [indicator_of_mem (mem_Iio.mpr hj)]
        by_contra hne
        have := (hwpos j).mp (lt_of_le_of_ne (hw0 j) (Ne.symm hne))
        linarith [this.1.1]
      · rw [indicator_of_notMem (fun h => hj (mem_Iio.mp h))]
    simp [this]
  · -- G0
    unfold wClock; rw [zero_add]; exact tsum_nonneg (hind0 _)
  · -- grow
    intro s hs t ht hst
    unfold wClock
    have := hmonoind (Iic s) (Iic t) (Iic_subset_Iic.mpr hst)
    linarith
  · -- rc
    intro t ht
    unfold wClock
    exact (continuousWithinAt_id).add (hrc t)
  · -- Gm_ge
    intro t ht s hs
    unfold wClock wClockLeft
    have := hmonoind (Iic s) (Iio t) (Iic_subset_Iio.mpr hs.2)
    linarith [hs.2]
  · -- Gm_approx
    intro t ht ε hε
    have hlim : Tendsto (wClock w) (𝓝[<] t) (𝓝 (wClockLeft w t)) := by
      unfold wClock wClockLeft
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).add (hlc t)
    have hev : ∀ᶠ s in 𝓝[<] t, wClockLeft w t - ε < wClock w s ∧ s ∈ Ico 0 t := by
      refine (hlim.eventually (lt_mem_nhds (by linarith))).and ?_
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ⟨hs.1.le, hs.2⟩
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    exact ⟨s, hs2, hs1⟩
  · -- jump_iff
    intro t ht
    have hsplit : ∀ j, (Iic t).indicator w j = (Iio t).indicator w j + (if j = t then w t else 0) := by
      intro j
      rcases lt_trichotomy j t with hjt | hjt | hjt
      · rw [indicator_of_mem (show j ∈ Iic t from hjt.le), indicator_of_mem (show j ∈ Iio t from hjt),
          if_neg hjt.ne, add_zero]
      · subst hjt
        rw [indicator_of_mem (mem_Iic.mpr le_rfl),
          indicator_of_notMem (fun h => lt_irrefl j (mem_Iio.mp h)), if_pos rfl, zero_add]
      · rw [indicator_of_notMem (fun h => (not_le.mpr hjt) (mem_Iic.mp h)),
          indicator_of_notMem (fun h => (not_lt.mpr hjt.le) (mem_Iio.mp h)), if_neg hjt.ne', add_zero]
    have hsumeq : ∑' j, (Iic t).indicator w j = ∑' j, (Iio t).indicator w j + w t := by
      rw [tsum_congr hsplit, (hsum _).tsum_add (summable_of_ne_finset_zero (s := {t})
        (fun j hj => by rw [Finset.mem_singleton] at hj; rw [if_neg hj])), tsum_ite_eq]
    unfold wClock wClockLeft
    rw [hsumeq]
    constructor
    · intro h; have := (hwpos t).mp (by linarith); exact this.2
    · intro h; have := (hwpos t).mpr ⟨ht, h⟩; linarith

/-- Every path of `𝔻[0,T]` has a strictly increasing parametrization. -/
lemma exists_strict_param (ξ : DPath T) (hT : 0 < T) :
    ∃ Pu Pt : ℝ → ℝ, IsParam ξ Pu Pt ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂) := by
  obtain ⟨w, hw, hw0, hwpos⟩ := exists_weight ξ
  exact ⟨_, _, GoodClock.clock_param (goodClock_of_weight ξ hT hw hw0 hwpos) hT⟩

theorem dM1_pseudoMetric' (T : ℝ) (hT : 0 < T) :
    (∀ ξ : DPath T, dM1 ξ ξ = 0) ∧
      ∀ ξ ζ η : DPath T, dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  refine ⟨fun ξ => ?_, fun ξ ζ η => ?_⟩
  · obtain ⟨Pu, Pt, hP, -⟩ := exists_strict_param ξ hT
    exact dM1_self_of_param hP
  · obtain ⟨Pu, Pt, hP, hs⟩ := exists_strict_param ζ hT
    exact dM1_triangle_of_strict hT hP hs

end ReflectedRWLDP.SamplePath


open ReflectedRWLDP.SamplePath in
theorem solution (T : ℝ) (hT : 0 < T) :
    (∀ ξ : DPath T, dM1 ξ ξ = 0) ∧
      ∀ ξ ζ η : DPath T, dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η :=
  ReflectedRWLDP.SamplePath.dM1_pseudoMetric' T hT

-- Prove2me | solution 1 for PersuasionStopping.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:11:27.179656+00:00
-- url     : https://prove2.me/submissions/92458810-721f-4005-b156-8d3fc3e2c780

import Mathlib
import Definitions.hex_5c.hex_d2.Def_PersuasionStopping_Binary
import Theorems.hex_fd.hex_41.Thm_PersuasionStopping_Binary_fL_props
import Theorems.hex_e2.hex_35.Thm_PersuasionStopping_theorem_1_sufficiency

open MeasureTheory Set Filter Topology Real

namespace T2N
open PersuasionStopping

/-- value formula of `f^ℓ_{x,y}` -/
noncomputable def VS (μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 - (2 * μ0 - x)) * (vl + hl x) +
    (2 * μ0 - x) * ((∫ s in x..y, exp (x - s) * (vl + hl s)) + exp (x - y) * (vr + hr y))

lemma opt {Tbar μ0 vl vr t1 t2 : ℝ} {hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ}
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0)
    (ht2 : t2 < Binary.muStarInv μ0 t1) (hT : t2 < Tbar)
    (hS : (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 t1 t2))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hxμ : x < μ0) (hy : y ≤ Binary.muStarInv μ0 x)
    (hyT : y ≤ Tbar) :
    VS μ0 vl vr hl hr x y ≤ VS μ0 vl vr hl hr t1 t2 := by
  have hlc : ContinuousOn hl (Ici 0) := fun t ht => (hE.hl_deriv t ht).continuousWithinAt
  have h1 := Binary.fL_props Tbar μ0 vl vr x y hl hr hE.prior_pos hE.prior_lt hx hxy hxμ hy hyT hlc
  have h2 := Binary.fL_props Tbar μ0 vl vr t1 t2 hl hr hE.prior_pos hE.prior_lt ht1 ht12 ht1μ
    ht2.le hT.le hlc
  have := hS.2 _ h1.1
  rw [h1.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2] at this
  exact this

lemma slope_pos {φ : ℝ → ℝ} {d x0 : ℝ} (h : HasDerivAt φ d x0) (hd : 0 < d) (h0 : φ x0 = 0) :
    ∀ᶠ y in 𝓝[>] x0, 0 < φ y := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono _ (fun y (hy : y ∈ Ioi x0) => ne_of_gt hy))
  filter_upwards [ht.eventually (eventually_gt_nhds hd), self_mem_nhdsWithin] with y hs hy
  rw [slope_def_field, h0, sub_zero] at hs
  exact (div_pos_iff_of_pos_right (sub_pos.2 hy)).1 hs

lemma cont_pos {φ : ℝ → ℝ} {x0 : ℝ} (h : ContinuousWithinAt φ (Ici x0) x0) (hd : 0 < φ x0) :
    ∀ᶠ y in 𝓝[>] x0, 0 < φ y :=
  (h.mono Ioi_subset_Ici_self).eventually (eventually_gt_nhds hd)

lemma no_gain {G G' : ℝ → ℝ} {x0 : ℝ}
    (hloc : ∀ᶠ y in 𝓝[>] x0, G y ≤ G x0)
    (hpos : ∀ᶠ y in 𝓝[>] x0, 0 < G' y)
    (hder : ∀ᶠ y in 𝓝[>] x0, HasDerivAt G (G' y) y)
    (hc : ContinuousWithinAt G (Ici x0) x0) : False := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hpos.and hder)
  obtain ⟨y, hyG, hyI⟩ := (hloc.and (Ioo_mem_nhdsGT hu)).exists
  have hcont : ContinuousOn G (Icc x0 y) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h | h
    · subst h; exact hc.mono Icc_subset_Ici_self
    · exact (hsub ⟨h, lt_of_le_of_lt hz.2 hyI.2⟩).2.continuousAt.continuousWithinAt
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope G G' hyI.1 hcont
    (fun z hz => (hsub ⟨hz.1, hz.2.trans hyI.2⟩).2)
  have hpc := (hsub ⟨hc1.1, hc1.2.trans hyI.2⟩).1
  rw [hc2] at hpc
  have := (div_pos_iff_of_pos_right (sub_pos.2 hyI.1)).1 hpc
  linarith

lemma int_exp_factor (x y : ℝ) (k : ℝ → ℝ) :
    ∫ s in x..y, exp (x - s) * k s = exp x * ∫ s in x..y, exp (-s) * k s := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext s; rw [sub_eq_add_neg, exp_add]; ring

lemma cont_sub {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousOn g (uIcc a b) :=
  hg.mono (fun s hs => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hs; exact ha.trans hs.1
    · rw [uIcc_of_ge h] at hs; exact hb.trans hs.1)

lemma prim_left {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    HasDerivAt (fun u => ∫ s in u..y, g s) (-g x) x := by
  have hgo : ContinuousOn g (Ioi 0) := hg.mono Ioi_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_left ((cont_sub hg hx.le hy).intervalIntegrable)
    (hgo.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hgo.continuousAt (Ioi_mem_nhds hx))

lemma prim_right {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    HasDerivAt (fun u => ∫ s in x..u, g s) (g y) y := by
  have hgo : ContinuousOn g (Ioi 0) := hg.mono Ioi_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right ((cont_sub hg hx hy.le).intervalIntegrable)
    (hgo.stronglyMeasurableAtFilter isOpen_Ioi y hy) (hgo.continuousAt (Ioi_mem_nhds hy))

lemma prim_cont0 {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {y : ℝ} (hy : 0 < y) :
    ContinuousWithinAt (fun u => ∫ s in u..y, g s) (Ici 0) 0 := by
  have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
    ((cont_sub hg le_rfl hy.le).integrableOn_compact isCompact_uIcc)
  rw [uIcc_of_le hy.le] at h
  exact (h 0 ⟨le_rfl, hy.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hy)

/-- integration by parts identity -/
lemma B_ident {μ0 vl vr : ℝ} {hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ}
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) {x t2 : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t2) :
    (∫ s in x..t2, exp (x - s) * (vl + hl s)) + exp (x - t2) * (vr + hr t2) =
      vl + hl x + Binary.psiL hl1 hr1 x t2 +
        exp (x - t2) * (vr - vl + (hr t2 - hl t2) - hr1 t2) := by
  have hlc : ContinuousOn hl (Ici 0) := fun t ht => (hE.hl_deriv t ht).continuousWithinAt
  have hl1c : ContinuousOn hl1 (Ici 0) := fun t ht => (hE.hl1_deriv t ht).continuousWithinAt
  have hsub : Icc x t2 ⊆ Ici 0 := fun s hs => hx.trans hs.1
  have hc1 : ContinuousOn (fun s => exp (x - s) * (vl + hl s)) (Ici 0) :=
    ((continuous_const.sub continuous_id).rexp.continuousOn).mul (continuousOn_const.add hlc)
  have hc2 : ContinuousOn (fun s => exp (x - s) * hl1 s) (Ici 0) :=
    ((continuous_const.sub continuous_id).rexp.continuousOn).mul hl1c
  have hi1 := (cont_sub hc1 hx (hx.trans hxt)).intervalIntegrable (μ := volume)
  have hi2 := (cont_sub hc2 hx (hx.trans hxt)).intervalIntegrable (μ := volume)
  have hftc : ∫ s in x..t2, (exp (x - s) * (vl + hl s) - exp (x - s) * hl1 s) =
      (-(exp (x - t2) * (vl + hl t2))) - (-(exp (x - x) * (vl + hl x))) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => -(exp (x - s) * (vl + hl s))) hxt
    · exact ((((continuous_const.sub continuous_id).rexp.continuousOn).mul
        (continuousOn_const.add (hlc.mono hsub))).neg)
    · intro s hs
      have hs0 : 0 < s := lt_of_le_of_lt hx hs.1
      have hd := (hE.hl_deriv s hs0.le).hasDerivAt (Ici_mem_nhds hs0)
      have he : HasDerivAt (fun u => exp (x - u)) (exp (x - s) * (0 - 1)) s :=
        ((hasDerivAt_const s x).sub (hasDerivAt_id s)).exp
      have := (he.mul ((hasDerivAt_const s vl).add hd)).neg
      exact this.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]; ring)
    · exact hi1.sub hi2
  rw [intervalIntegral.integral_sub hi1 hi2] at hftc
  unfold Binary.psiL
  rw [sub_self, exp_zero] at hftc
  linear_combination hftc

lemma muStarInv_cont (μ0 t1 : ℝ) (hμ : 0 < μ0) (h : t1 < 2 * μ0) :
    ContinuousAt (fun x => Binary.muStarInv μ0 x) t1 := by
  have : (fun x => Binary.muStarInv μ0 x) = fun x => x + log ((2 * μ0 - x) / μ0) := rfl
  rw [this]
  exact continuousAt_id.add (((continuousAt_const.sub continuousAt_id).div_const μ0).log
    (by simp only [Pi.sub_apply, id]; exact (div_pos (by linarith) hμ).ne'))

/-- derivative of `y ↦ VS t1 y` -/
lemma F_deriv {μ0 vl vr : ℝ} {hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ}
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) {t1 y : ℝ} (ht1 : 0 ≤ t1) (hy : 0 < y) :
    HasDerivAt (fun u => VS μ0 vl vr hl hr t1 u)
      ((2 * μ0 - t1) * (exp (t1 - y) * (hr1 y - (vr - vl) - (hr y - hl y)))) y := by
  have hlc : ContinuousOn hl (Ici 0) := fun t ht => (hE.hl_deriv t ht).continuousWithinAt
  have hc1 : ContinuousOn (fun s => exp (t1 - s) * (vl + hl s)) (Ici 0) :=
    ((continuous_const.sub continuous_id).rexp.continuousOn).mul (continuousOn_const.add hlc)
  have hI := prim_right hc1 ht1 hy
  have he : HasDerivAt (fun u => exp (t1 - u)) (exp (t1 - y) * (0 - 1)) y :=
    ((hasDerivAt_const y t1).sub (hasDerivAt_id y)).exp
  have hr' := (hE.hr_deriv y hy.le).hasDerivAt (Ici_mem_nhds hy)
  have hB := hI.add (he.mul ((hasDerivAt_const y vr).add hr'))
  have hF := (hasDerivAt_const y ((1 - (2 * μ0 - t1)) * (vl + hl t1))).add (hB.const_mul (2 * μ0 - t1))
  unfold VS
  exact hF.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]; ring)

/-- derivative of `x ↦ VS x t2` -/
lemma G_deriv {μ0 vl vr : ℝ} {hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ}
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) {x t2 : ℝ} (hx : 0 < x) (ht2 : 0 ≤ t2) :
    HasDerivAt (fun u => VS μ0 vl vr hl hr u t2)
      ((1 - (2 * μ0 - x)) * (vl + hl x + hl1 x -
        ((∫ s in x..t2, exp (x - s) * (vl + hl s)) + exp (x - t2) * (vr + hr t2)))) x := by
  have hlc : ContinuousOn hl (Ici 0) := fun t ht => (hE.hl_deriv t ht).continuousWithinAt
  have hc1 : ContinuousOn (fun s => exp (-s) * (vl + hl s)) (Ici 0) :=
    ((continuous_neg).rexp.continuousOn).mul (continuousOn_const.add hlc)
  have hfun : (fun u => VS μ0 vl vr hl hr u t2) = fun u =>
      (1 - (2 * μ0 - u)) * (vl + hl u) + (2 * μ0 - u) *
        (exp u * ((∫ s in u..t2, exp (-s) * (vl + hl s)) + exp (-t2) * (vr + hr t2))) := by
    funext u
    unfold VS
    rw [int_exp_factor, sub_eq_add_neg u t2, exp_add]
    ring
  have hI := prim_left hc1 hx ht2
  have hl' := (hE.hl_deriv x hx.le).hasDerivAt (Ici_mem_nhds hx)
  have hc : HasDerivAt (fun u => 2 * μ0 - u) (0 - 1) x := (hasDerivAt_const x _).sub (hasDerivAt_id x)
  have hA := ((hasDerivAt_const x (1 : ℝ)).sub hc).mul ((hasDerivAt_const x vl).add hl')
  have hB := hc.mul ((hasDerivAt_exp x).mul (hI.add (hasDerivAt_const x (exp (-t2) * (vr + hr t2)))))
  rw [hfun]
  have hexp : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine (hA.add hB).congr_deriv ?_
  rw [int_exp_factor, sub_eq_add_neg x t2, exp_add]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]
  linear_combination (-(2 * μ0 - x) * (vl + hl x)) * hexp

/-- psiL as exp times primitive -/
lemma psiL_eq (hl1 hr1 : ℝ → ℝ) (x t2 : ℝ) :
    Binary.psiL hl1 hr1 x t2 = exp x * ((∫ s in x..t2, exp (-s) * hl1 s) + exp (-t2) * hr1 t2) := by
  unfold Binary.psiL
  rw [int_exp_factor, sub_eq_add_neg x t2, exp_add]
  ring

lemma K_deriv {μ0 : ℝ} {hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ}
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) {x t2 : ℝ} (hx : 0 < x) (ht2 : 0 ≤ t2) :
    HasDerivAt (fun u => hl1 u - Binary.psiL hl1 hr1 u t2)
      (hl2 x - Binary.psiL hl1 hr1 x t2 + hl1 x) x := by
  have hl1c : ContinuousOn hl1 (Ici 0) := fun t ht => (hE.hl1_deriv t ht).continuousWithinAt
  have hc1 : ContinuousOn (fun s => exp (-s) * hl1 s) (Ici 0) :=
    ((continuous_neg).rexp.continuousOn).mul hl1c
  have hfun : (fun u => hl1 u - Binary.psiL hl1 hr1 u t2) = fun u =>
      hl1 u - exp u * ((∫ s in u..t2, exp (-s) * hl1 s) + exp (-t2) * hr1 t2) := by
    funext u; rw [psiL_eq]
  have hI := prim_left hc1 hx ht2
  have hd := (hE.hl1_deriv x hx.le).hasDerivAt (Ici_mem_nhds hx)
  have hB := hd.sub ((hasDerivAt_exp x).mul (hI.add (hasDerivAt_const x (exp (-t2) * hr1 t2))))
  rw [hfun]
  have hexp : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine hB.congr_deriv ?_
  rw [psiL_eq]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]
  linear_combination (hl1 x) * hexp

theorem t2_nec (Tbar μ0 vl vr t1 t2 : ℝ) (hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ)
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) (hv : vl ≤ vr)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 < Binary.muStarInv μ0 t1)
    (hT : t2 < Tbar) :
    (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 t1 t2) →
      vr - vl + (hr t2 - hl t2) = hr1 t2 ∧
      (hl1 t1 ≤ Binary.psiL hl1 hr1 t1 t2 ∧ (0 < t1 → Binary.psiL hl1 hr1 t1 t2 = hl1 t1)) ∧
      (hl2 t1 * t1 ≤ 0 ∧ hr2 t2 ≤ hr1 t2 - hl1 t2) := by
  intro hS
  have hμ0 := hE.prior_pos
  have hμ1 := hE.prior_lt
  have ht2p : 0 < t2 := lt_of_le_of_lt ht1 ht12
  have hc : 0 < 2 * μ0 - t1 := by linarith
  -- t2 direction
  set D : ℝ → ℝ := fun y => hr1 y - (vr - vl) - (hr y - hl y) with hD
  have hloc2 : ∀ᶠ y in 𝓝 t2, VS μ0 vl vr hl hr t1 y ≤ VS μ0 vl vr hl hr t1 t2 := by
    filter_upwards [eventually_gt_nhds ht12, eventually_lt_nhds ht2, eventually_lt_nhds hT]
      with y h1 h2 h3
    exact opt hE ht1 ht12 ht1μ ht2 hT hS ht1 h1 ht1μ h2.le h3.le
  have hFd := F_deriv (vl := vl) (vr := vr) hE ht1 ht2p
  have hD0 : D t2 = 0 := by
    have h0 := IsLocalMax.hasDerivAt_eq_zero hloc2 hFd
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (exp_pos _).ne'
      · exact h
  have ha : vr - vl + (hr t2 - hl t2) = hr1 t2 := by
    simp only [hD] at hD0; linarith
  have hc2 : hr2 t2 ≤ hr1 t2 - hl1 t2 := by
    by_contra hneg
    push Not at hneg
    have hDd : HasDerivAt D (hr2 t2 - (0 + (hr1 t2 - hl1 t2))) t2 := by
      have h1 := (hE.hr1_deriv t2 ht2p.le).hasDerivAt (Ici_mem_nhds ht2p)
      have h2 := (hE.hr_deriv t2 ht2p.le).hasDerivAt (Ici_mem_nhds ht2p)
      have h3 := (hE.hl_deriv t2 ht2p.le).hasDerivAt (Ici_mem_nhds ht2p)
      have := (h1.sub (hasDerivAt_const t2 (vr - vl))).sub (h2.sub h3)
      exact this.congr_deriv (by ring)
    have hpos := slope_pos hDd (by linarith) hD0
    refine no_gain (G' := fun y => (2 * μ0 - t1) * (exp (t1 - y) * D y))
      (hloc2.filter_mono nhdsWithin_le_nhds) ?_ ?_ hFd.continuousAt.continuousWithinAt
    · filter_upwards [hpos] with y hy
      exact mul_pos hc (mul_pos (exp_pos _) hy)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact F_deriv hE ht1 (ht2p.trans hy)
  -- t1 direction
  have hK : ∀ x, 0 ≤ x → x ≤ t2 →
      vl + hl x + hl1 x - ((∫ s in x..t2, exp (x - s) * (vl + hl s)) + exp (x - t2) * (vr + hr t2))
        = hl1 x - Binary.psiL hl1 hr1 x t2 := by
    intro x hx hxt
    rw [B_ident hE hx hxt, ha, sub_self, mul_zero]
    ring
  have hreg : ∀ᶠ x in 𝓝 t1, x < t2 ∧ x < μ0 ∧ t2 < Binary.muStarInv μ0 x := by
    filter_upwards [eventually_lt_nhds ht12, eventually_lt_nhds ht1μ,
      (continuousAt_const.eventually_lt (muStarInv_cont μ0 t1 hμ0 (by linarith)) ht2)]
      with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hGd : ∀ x, 0 < x → x < t2 → HasDerivAt (fun u => VS μ0 vl vr hl hr u t2)
      ((1 - (2 * μ0 - x)) * (hl1 x - Binary.psiL hl1 hr1 x t2)) x := by
    intro x hx hxt
    have := G_deriv (vl := vl) (vr := vr) hE hx ht2p.le
    rwa [hK x hx.le hxt.le] at this
  have hcx : ∀ x, 0 ≤ x → 0 < 1 - (2 * μ0 - x) := fun x hx => by linarith
  rcases eq_or_lt_of_le ht1 with h0 | hpos1
  · -- t1 = 0
    subst h0
    refine ⟨ha, ⟨?_, fun h => absurd h (lt_irrefl _)⟩, ⟨by simp, hc2⟩⟩
    by_contra hneg
    push Not at hneg
    have hl1c : ContinuousOn hl1 (Ici 0) := fun t ht => (hE.hl1_deriv t ht).continuousWithinAt
    have hlc : ContinuousOn hl (Ici 0) := fun t ht => (hE.hl_deriv t ht).continuousWithinAt
    have hKc : ContinuousWithinAt (fun u => hl1 u - Binary.psiL hl1 hr1 u t2) (Ici 0) 0 := by
      have hc1 : ContinuousOn (fun s => exp (-s) * hl1 s) (Ici 0) :=
        ((continuous_neg).rexp.continuousOn).mul hl1c
      have hfun : (fun u => hl1 u - Binary.psiL hl1 hr1 u t2) = fun u =>
          hl1 u - exp u * ((∫ s in u..t2, exp (-s) * hl1 s) + exp (-t2) * hr1 t2) := by
        funext u; rw [psiL_eq]
      rw [hfun]
      exact (hl1c 0 (le_refl (0:ℝ))).sub ((continuous_exp.continuousWithinAt).mul
        ((prim_cont0 hc1 ht2p).add continuousWithinAt_const))
    have hGc : ContinuousWithinAt (fun u => VS μ0 vl vr hl hr u t2) (Ici 0) 0 := by
      have hc1 : ContinuousOn (fun s => exp (-s) * (vl + hl s)) (Ici 0) :=
        ((continuous_neg).rexp.continuousOn).mul (continuousOn_const.add hlc)
      have hfun : (fun u => VS μ0 vl vr hl hr u t2) = fun u =>
          (1 - (2 * μ0 - u)) * (vl + hl u) + (2 * μ0 - u) *
            (exp u * ((∫ s in u..t2, exp (-s) * (vl + hl s)) + exp (-t2) * (vr + hr t2))) := by
        funext u
        unfold VS
        rw [int_exp_factor, sub_eq_add_neg u t2, exp_add]
        ring
      rw [hfun]
      exact ((continuousWithinAt_const.sub (continuousWithinAt_const.sub continuousWithinAt_id)).mul
        (continuousWithinAt_const.add (hlc 0 (le_refl (0:ℝ))))).add
        ((continuousWithinAt_const.sub continuousWithinAt_id).mul
          ((continuous_exp.continuousWithinAt).mul
            ((prim_cont0 hc1 ht2p).add continuousWithinAt_const)))
    have hKpos := cont_pos hKc (by linarith)
    apply no_gain (G := fun u => VS μ0 vl vr hl hr u t2)
      (G' := fun x => (1 - (2 * μ0 - x)) * (hl1 x - Binary.psiL hl1 hr1 x t2)) ?_ ?_ ?_ hGc
    · filter_upwards [hreg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
      exact opt hE le_rfl ht12 ht1μ ht2 hT hS (le_of_lt hx0) hx.1 hx.2.1 hx.2.2.le hT.le
    · filter_upwards [hKpos, self_mem_nhdsWithin] with x hx hx0
      exact mul_pos (hcx x (le_of_lt hx0)) hx
    · filter_upwards [hreg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
      exact hGd x hx0 hx.1
  · -- t1 > 0
    have hloc1 : ∀ᶠ x in 𝓝 t1, VS μ0 vl vr hl hr x t2 ≤ VS μ0 vl vr hl hr t1 t2 := by
      filter_upwards [hreg, eventually_gt_nhds hpos1] with x hx hx0
      exact opt hE ht1 ht12 ht1μ ht2 hT hS hx0.le hx.1 hx.2.1 hx.2.2.le hT.le
    have hG1 := hGd t1 hpos1 ht12
    have hK0 : hl1 t1 - Binary.psiL hl1 hr1 t1 t2 = 0 := by
      have h0 := IsLocalMax.hasDerivAt_eq_zero hloc1 hG1
      rcases mul_eq_zero.1 h0 with h | h
      · linarith [hcx t1 ht1]
      · exact h
    refine ⟨ha, ⟨by linarith, fun _ => by linarith⟩, ⟨?_, hc2⟩⟩
    have hl2n : hl2 t1 ≤ 0 := by
      by_contra hneg
      push Not at hneg
      have hKd := K_deriv hE hpos1 ht2p.le (hr1 := hr1)
      have hpos := slope_pos hKd (by linarith) hK0
      refine no_gain (G' := fun x => (1 - (2 * μ0 - x)) * (hl1 x - Binary.psiL hl1 hr1 x t2))
        (hloc1.filter_mono nhdsWithin_le_nhds) ?_ ?_ hG1.continuousAt.continuousWithinAt
      · filter_upwards [hpos, self_mem_nhdsWithin] with x hx hx0
        exact mul_pos (hcx x (ht1.trans hx0.le)) hx
      · filter_upwards [hreg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
        exact hGd x (hpos1.trans hx0) hx.1
    nlinarith

end T2N

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace T2S

open PersuasionStopping PersuasionStopping.Binary

/-! ## Calculus helpers -/

/-- Extension of a function on `[0, ∞)` to `ℝ` by its value at `0`. -/
noncomputable def ext (h : ℝ → ℝ) : ℝ → ℝ := fun t => h (max t 0)

lemma ext_eq (h : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : ext h t = h t := by
  simp [ext, max_eq_left ht]

lemma contOn_of_deriv {h h' : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt h (h' t) (Ici 0) t) : ContinuousOn h (Ici 0) :=
  fun t ht => (hd t ht).continuousWithinAt

lemma ext_cont {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0)) : Continuous (ext h) :=
  hc.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)

lemma deriv_nonneg_of_mono {h h' : ℝ → ℝ} (hm : StrictMonoOn h (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt h (h' t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ h' t := by
  have h1 : HasDerivWithinAt h (h' t) (Ici t) t := (hd t ht).mono (Ici_subset_Ici.2 ht)
  have hacc : AccPt t (𝓟 (Ici t)) := by
    have he : Ici t \ {t} = Ioi t := by
      ext x
      simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
      · intro h; exact ⟨h.le, h.ne'⟩
    rw [accPt_principal_iff_nhdsWithin, he]; infer_instance
  exact h1.nonneg_of_monotoneOn hacc (hm.monotoneOn.mono (Ici_subset_Ici.2 ht))

lemma mono_of {f f' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, 0 ≤ x → HasDerivWithinAt f (f' x) (Ici 0) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun x hx => le_trans ha hx.1
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b)
    (fun x hx => (h x (hsub hx)).continuousWithinAt.mono hsub) ?_ ?_
  · intro x hx
    exact (h x (hsub (interior_subset hx))).mono (interior_subset.trans hsub)
  · intro x hx; rw [interior_Icc] at hx; exact hpos x hx

lemma anti_of {f f' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, 0 ≤ x → HasDerivWithinAt f (f' x) (Ici 0) x)
    (hneg : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun x hx => le_trans ha hx.1
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b)
    (fun x hx => (h x (hsub hx)).continuousWithinAt.mono hsub) ?_ ?_
  · intro x hx
    exact (h x (hsub (interior_subset hx))).mono (interior_subset.trans hsub)
  · intro x hx; rw [interior_Icc] at hx; exact hneg x hx

/-! ## The function `Ψ(·, t2)` with the extended `h'_ℓ` -/

/-- `Ψ(t, t2)` computed with `h'_ℓ` extended to `ℝ`. -/
noncomputable def Psi (hl1 hr1 : ℝ → ℝ) (t2 t : ℝ) : ℝ :=
  (∫ s in t..t2, exp (t - s) * ext hl1 s) + exp (t - t2) * hr1 t2

/-- `Ψ_t = Ψ − h'_ℓ`, the multiplier density. -/
noncomputable def lam (hl1 hr1 : ℝ → ℝ) (t2 s : ℝ) : ℝ := Psi hl1 hr1 t2 s - ext hl1 s

lemma Psi_eq' (hl1 hr1 : ℝ → ℝ) (t2 t : ℝ) :
    Psi hl1 hr1 t2 t =
      exp t * -(∫ s in t2..t, exp (-s) * ext hl1 s) + exp (t - t2) * hr1 t2 := by
  unfold Psi
  rw [intervalIntegral.integral_symm t2 t]
  congr 1
  rw [mul_neg, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only
  rw [show t - s = t + -s by ring, Real.exp_add]; ring

lemma Psi_hasDerivAt {hl1 : ℝ → ℝ} (hc : ContinuousOn hl1 (Ici 0)) (hr1 : ℝ → ℝ) (t2 t : ℝ) :
    HasDerivAt (Psi hl1 hr1 t2) (lam hl1 hr1 t2 t) t := by
  have hg : Continuous (ext hl1) := ext_cont hc
  have hJ : HasDerivAt (fun u => ∫ s in t2..u, exp (-s) * ext hl1 s) (exp (-t) * ext hl1 t) t :=
    (Continuous.integral_hasStrictDerivAt (f := fun s => exp (-s) * ext hl1 s)
      (by fun_prop) t2 t).hasDerivAt
  have hE : HasDerivAt (fun u => exp (u - t2) * hr1 t2) (exp (t - t2) * hr1 t2) t := by
    have := ((hasDerivAt_id' t).sub_const t2).exp.mul_const (hr1 t2)
    exact this.congr_deriv (by ring)
  have hF := ((Real.hasDerivAt_exp t).mul hJ.neg).add hE
  have hF' := hF.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u => Psi_eq' hl1 hr1 t2 u))
  refine hF'.congr_deriv ?_
  have hx : exp t * -(exp (-t) * ext hl1 t) = - ext hl1 t := by
    rw [mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  unfold lam
  rw [Psi_eq']
  simp only [Pi.neg_apply]
  linear_combination hx

lemma Psi_cont {hl1 : ℝ → ℝ} (hc : ContinuousOn hl1 (Ici 0)) (hr1 : ℝ → ℝ) (t2 : ℝ) :
    Continuous (Psi hl1 hr1 t2) :=
  continuous_iff_continuousAt.2 (fun x => (Psi_hasDerivAt hc hr1 t2 x).continuousAt)

lemma lam_cont {hl1 : ℝ → ℝ} (hc : ContinuousOn hl1 (Ici 0)) (hr1 : ℝ → ℝ) (t2 : ℝ) :
    Continuous (lam hl1 hr1 t2) :=
  (Psi_cont hc hr1 t2).sub (ext_cont hc)

lemma psiL_eq (hl1 hr1 : ℝ → ℝ) {t2 t : ℝ} (ht2 : 0 ≤ t2) (ht : 0 ≤ t) :
    psiL hl1 hr1 t t2 = Psi hl1 hr1 t2 t := by
  unfold psiL Psi
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have : 0 ≤ s := by
    rcases (mem_uIcc.1 hs) with h | h
    · linarith [h.1]
    · linarith [h.1]
  simp only [ext_eq hl1 this]

lemma derivWithin_psiL {hl1 : ℝ → ℝ} (hc : ContinuousOn hl1 (Ici 0)) (hr1 : ℝ → ℝ)
    {t2 t : ℝ} (ht2 : 0 ≤ t2) (ht : 0 ≤ t) :
    derivWithin (fun s => psiL hl1 hr1 s t2) (Ici t) t = lam hl1 hr1 t2 t := by
  have h1 : HasDerivWithinAt (fun s => psiL hl1 hr1 s t2) (lam hl1 hr1 t2 t) (Ici t) t := by
    refine (Psi_hasDerivAt hc hr1 t2 t).hasDerivWithinAt.congr ?_ ?_
    · intro s hs; exact psiL_eq hl1 hr1 ht2 (le_trans ht hs)
    · exact psiL_eq hl1 hr1 ht2 ht
  exact h1.derivWithin (uniqueDiffWithinAt_Ici t)

/-! ## The functions `A`, `B` and their bounds -/

/-- `∫_{t1}^{max(t,t1)} λ`. -/
noncomputable def RF (hl1 hr1 : ℝ → ℝ) (t1 t2 t : ℝ) : ℝ :=
  ∫ s in t1..max t t1, lam hl1 hr1 t2 s

/-- `∫_{t1}^{max(t,t1)} s λ(s) ds`. -/
noncomputable def SF (hl1 hr1 : ℝ → ℝ) (t1 t2 t : ℝ) : ℝ :=
  ∫ s in t1..max t t1, s * lam hl1 hr1 t2 s

lemma RF_of_le (hl1 hr1 : ℝ → ℝ) {t1 t2 t : ℝ} (h : t ≤ t1) : RF hl1 hr1 t1 t2 t = 0 := by
  simp [RF, max_eq_right h]

lemma SF_of_le (hl1 hr1 : ℝ → ℝ) {t1 t2 t : ℝ} (h : t ≤ t1) : SF hl1 hr1 t1 t2 t = 0 := by
  simp [SF, max_eq_right h]

lemma RF_of_ge {hl1 : ℝ → ℝ} (hc : ContinuousOn hl1 (Ici 0)) (hr1 : ℝ → ℝ) {t1 t2 t : ℝ}
    (h : t1 ≤ t) : RF hl1 hr1 t1 t2 t = Psi hl1 hr1 t2 t - Psi hl1 hr1 t2 t1 := by
  unfold RF
  rw [max_eq_left h]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Psi_hasDerivAt hc hr1 t2 x)
    ((lam_cont hc hr1 t2).intervalIntegrable _ _)

lemma SF_of_ge (hl1 hr1 : ℝ → ℝ) {t1 t2 t : ℝ} (h : t1 ≤ t) :
    SF hl1 hr1 t1 t2 t = ∫ s in t1..t, s * lam hl1 hr1 t2 s := by
  unfold SF; rw [max_eq_left h]

lemma AB_facts (Tbar vl vr t1 t2 : ℝ) (hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (hT : t2 < Tbar)
    (hld : ∀ t, 0 ≤ t → HasDerivWithinAt hl (hl1 t) (Ici 0) t)
    (hrd : ∀ t, 0 ≤ t → HasDerivWithinAt hr (hr1 t) (Ici 0) t)
    (hl1d : ∀ t, 0 ≤ t → HasDerivWithinAt hl1 (hl2 t) (Ici 0) t)
    (hr1d : ∀ t, 0 ≤ t → HasDerivWithinAt hr1 (hr2 t) (Ici 0) t)
    (ha : vr - vl + (hr t2 - hl t2) = hr1 t2)
    (hb : 0 < t1 → Psi hl1 hr1 t2 t1 = hl1 t1)
    (hd1 : ∀ t, 0 ≤ t → t < t1 → hl2 t ≤ 0 ∧ hr2 t ≤ 0)
    (hd2 : ∀ s ∈ Icc t1 Tbar, hr2 s ≤ lam hl1 hr1 t2 s) :
    (∀ t ∈ Icc 0 Tbar, vl + hl t - (Psi hl1 hr1 t2 t1 + RF hl1 hr1 t1 t2 t) * t +
        SF hl1 hr1 t1 t2 t + RF hl1 hr1 t1 t2 t ≤ vl + hl t1 - Psi hl1 hr1 t2 t1 * t1) ∧
    (∀ t ∈ Icc t1 Tbar, vl + hl t - (Psi hl1 hr1 t2 t1 + RF hl1 hr1 t1 t2 t) * t +
        SF hl1 hr1 t1 t2 t + RF hl1 hr1 t1 t2 t = vl + hl t1 - Psi hl1 hr1 t2 t1 * t1) ∧
    (∀ t ∈ Icc 0 Tbar, vr + hr t - (Psi hl1 hr1 t2 t1 + RF hl1 hr1 t1 t2 t) * t +
        SF hl1 hr1 t1 t2 t - Psi hl1 hr1 t2 t1 ≤ vl + hl t1 - Psi hl1 hr1 t2 t1 * t1) ∧
    (vr + hr t2 - (Psi hl1 hr1 t2 t1 + RF hl1 hr1 t1 t2 t2) * t2 +
        SF hl1 hr1 t1 t2 t2 - Psi hl1 hr1 t2 t1 = vl + hl t1 - Psi hl1 hr1 t2 t1 * t1) := by
  have hl1c : ContinuousOn hl1 (Ici 0) := contOn_of_deriv hl1d
  set Ψ := Psi hl1 hr1 t2 with hΨdef
  set Ψ1 := Ψ t1 with hΨ1
  set lm := lam hl1 hr1 t2 with hlmdef
  set aL := vl + hl t1 - Ψ1 * t1 with haL
  have hΨd : ∀ x, HasDerivAt Ψ (lm x) x := fun x => Psi_hasDerivAt hl1c hr1 t2 x
  have hlmc : Continuous lm := lam_cont hl1c hr1 t2
  have hgeq : ∀ x, 0 ≤ x → ext hl1 x = hl1 x := fun x hx => ext_eq hl1 hx
  have hI : ∀ x, HasDerivAt (fun u => ∫ s in t1..u, s * lm s) (x * lm x) x := fun x =>
    (Continuous.integral_hasStrictDerivAt (f := fun s => s * lm s) (by fun_prop) t1 x).hasDerivAt
  -- A1 is constant on [t1, Tbar]
  set A1 : ℝ → ℝ := fun t => vl + hl t - Ψ t * t + (∫ s in t1..t, s * lm s) + Ψ t - Ψ1 with hA1
  have hA1d : ∀ x, 0 ≤ x → HasDerivWithinAt A1 0 (Ici 0) x := by
    intro x hx
    have := (((((hld x hx).const_add vl).sub
      ((hΨd x).mul (hasDerivAt_id' x)).hasDerivWithinAt).add (hI x).hasDerivWithinAt).add
      (hΨd x).hasDerivWithinAt).sub_const Ψ1
    refine this.congr_deriv ?_
    simp only [hlmdef, lam]
    rw [hgeq x hx]; ring
  have hA1c : ∀ x ∈ Icc t1 Tbar, A1 x = A1 t1 := by
    refine constant_of_has_deriv_right_zero ?_ ?_
    · intro x hx
      exact (hA1d x (le_trans ht1 hx.1)).continuousWithinAt.mono
        (fun y hy => le_trans ht1 hy.1)
    · intro x hx
      exact (hA1d x (le_trans ht1 hx.1)).mono (Ici_subset_Ici.2 (le_trans ht1 hx.1))
  have hA1t1 : A1 t1 = aL := by
    simp only [hA1, intervalIntegral.integral_same, haL]; rw [← hΨ1]; ring
  -- A on [t1, Tbar]
  have hAeq : ∀ t ∈ Icc t1 Tbar, vl + hl t - (Ψ1 + RF hl1 hr1 t1 t2 t) * t +
      SF hl1 hr1 t1 t2 t + RF hl1 hr1 t1 t2 t = aL := by
    intro t ht
    rw [RF_of_ge hl1c hr1 ht.1, SF_of_ge hl1 hr1 ht.1, ← hA1t1, ← hA1c t ht]
    simp only [hA1]; ring
  -- hl1 and hr1 antitone on [0, t1]
  have hl1a : AntitoneOn hl1 (Icc 0 t1) :=
    anti_of le_rfl hl1d (fun x hx => (hd1 x hx.1.le hx.2).1)
  have hr1a : AntitoneOn hr1 (Icc 0 t1) :=
    anti_of le_rfl hr1d (fun x hx => (hd1 x hx.1.le hx.2).2)
  -- A on [0, t1]
  have hAle0 : ∀ t ∈ Icc 0 t1, vl + hl t - Ψ1 * t ≤ aL := by
    have hm : MonotoneOn (fun t => vl + hl t - Ψ1 * t) (Icc 0 t1) := by
      refine mono_of (f' := fun x => hl1 x - Ψ1) le_rfl ?_ ?_
      · intro x hx
        exact (((hld x hx).const_add vl).sub
          ((hasDerivAt_id' x).const_mul Ψ1).hasDerivWithinAt).congr_deriv (by ring)
      · intro x hx
        have ht1p : 0 < t1 := lt_trans hx.1 hx.2
        have := hl1a ⟨hx.1.le, hx.2.le⟩ ⟨ht1, le_rfl⟩ hx.2.le
        show 0 ≤ hl1 x - Ψ1
        rw [hb ht1p]; linarith
    intro t ht
    exact hm ht ⟨ht1, le_rfl⟩ ht.2
  have hAle : ∀ t ∈ Icc 0 Tbar, vl + hl t - (Ψ1 + RF hl1 hr1 t1 t2 t) * t +
      SF hl1 hr1 t1 t2 t + RF hl1 hr1 t1 t2 t ≤ aL := by
    intro t ht
    rcases le_total t t1 with h | h
    · rw [RF_of_le hl1 hr1 h, SF_of_le hl1 hr1 h]
      have := hAle0 t ⟨ht.1, h⟩
      linarith
    · exact (hAeq t ⟨h, ht.2⟩).le
  -- D = hr1 - Ψ antitone on [t1, Tbar]
  have hDa : AntitoneOn (fun t => hr1 t - Ψ t) (Icc t1 Tbar) := by
    refine anti_of (f' := fun x => hr2 x - lm x) ht1 ?_ ?_
    · intro x hx
      exact ((hr1d x hx).sub (hΨd x).hasDerivWithinAt)
    · intro x hx
      have := hd2 x ⟨hx.1.le, hx.2.le⟩
      show hr2 x - lm x ≤ 0
      linarith
  have hΨt2 : Ψ t2 = hr1 t2 := by simp [hΨdef, Psi]
  have hD : ∀ t ∈ Icc t1 t2, 0 ≤ hr1 t - Ψ t := by
    intro t ht
    have := hDa ⟨ht.1, ht.2.trans hT.le⟩ ⟨ht12.le, hT.le⟩ ht.2
    simp only at this; linarith
  have hD' : ∀ t ∈ Icc t2 Tbar, hr1 t - Ψ t ≤ 0 := by
    intro t ht
    have := hDa ⟨ht12.le, hT.le⟩ ⟨ht12.le.trans ht.1, ht.2⟩ ht.1
    simp only at this; linarith
  -- B1
  set B1 : ℝ → ℝ := fun t => vr + hr t - Ψ t * t + (∫ s in t1..t, s * lm s) - Ψ1 with hB1
  have hB1d : ∀ x, 0 ≤ x → HasDerivWithinAt B1 (hr1 x - Ψ x) (Ici 0) x := by
    intro x hx
    have := ((((hrd x hx).const_add vr).sub
      ((hΨd x).mul (hasDerivAt_id' x)).hasDerivWithinAt).add (hI x).hasDerivWithinAt).sub_const Ψ1
    refine this.congr_deriv ?_
    ring
  have hB1m : MonotoneOn B1 (Icc t1 t2) :=
    mono_of ht1 hB1d (fun x hx => hD x ⟨hx.1.le, hx.2.le⟩)
  have hB1a : AntitoneOn B1 (Icc t2 Tbar) :=
    anti_of (ht1.trans ht12.le) hB1d (fun x hx => hD' x ⟨hx.1.le, hx.2.le⟩)
  have hB1t2 : B1 t2 = aL := by
    have h1 := hAeq t2 ⟨ht12.le, hT.le⟩
    rw [RF_of_ge hl1c hr1 ht12.le, SF_of_ge hl1 hr1 ht12.le, ← hΨdef, ← hlmdef] at h1
    simp only [hB1]
    rw [hΨt2] at h1 ⊢
    linear_combination h1 + ha
  -- B on [0, t1]
  have hB0 : ∀ t ∈ Icc 0 t1, vr + hr t - Ψ1 * t - Ψ1 ≤ B1 t1 := by
    have hm : MonotoneOn (fun t => vr + hr t - Ψ1 * t - Ψ1) (Icc 0 t1) := by
      refine mono_of (f' := fun x => hr1 x - Ψ1) le_rfl ?_ ?_
      · intro x hx
        exact ((((hrd x hx).const_add vr).sub
          ((hasDerivAt_id' x).const_mul Ψ1).hasDerivWithinAt).sub_const Ψ1).congr_deriv (by ring)
      · intro x hx
        have h1 := hr1a ⟨hx.1.le, hx.2.le⟩ ⟨ht1, le_rfl⟩ hx.2.le
        have h2 := hD t1 ⟨le_rfl, ht12.le⟩
        show 0 ≤ hr1 x - Ψ1
        linarith
    intro t ht
    have := hm ht ⟨ht1, le_rfl⟩ ht.2
    simp only at this
    have e : B1 t1 = vr + hr t1 - Ψ1 * t1 - Ψ1 := by
      simp only [hB1, intervalIntegral.integral_same]; rw [← hΨ1]; ring
    linarith
  refine ⟨hAle, hAeq, ?_, ?_⟩
  · intro t ht
    rcases le_total t t1 with h | h
    · rw [RF_of_le hl1 hr1 h, SF_of_le hl1 hr1 h]
      have h1 := hB0 t ⟨ht.1, h⟩
      have h2 := hB1m ⟨le_rfl, ht12.le⟩ ⟨ht12.le, le_rfl⟩ ht12.le
      linarith
    · have e : vr + hr t - (Ψ1 + RF hl1 hr1 t1 t2 t) * t + SF hl1 hr1 t1 t2 t - Ψ1 = B1 t := by
        rw [RF_of_ge hl1c hr1 h, SF_of_ge hl1 hr1 h]; simp only [hB1]; ring
      rw [e, ← hB1t2]
      rcases le_total t t2 with h' | h'
      · exact hB1m ⟨h, h'⟩ ⟨ht12.le, le_rfl⟩ h'
      · exact hB1a ⟨le_rfl, hT.le⟩ ⟨h', ht.2⟩ h'
  · rw [RF_of_ge hl1c hr1 ht12.le, SF_of_ge hl1 hr1 ht12.le, ← hB1t2]
    simp only [hB1]; ring

/-! ## The multiplier `Λ` -/

/-- `Λ = p δ_0 + ρ(s) ds` on `[t1, Tbar)`. -/
noncomputable def Lam (p : ℝ) (ρ : ℝ → ℝ) (t1 Tbar : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (0 : ℝ) +
    (volume.restrict (Ico t1 Tbar)).withDensity (fun s => ENNReal.ofReal (ρ s))

lemma Lam_finite (p : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (t1 Tbar : ℝ) :
    IsFiniteMeasure (Lam p ρ t1 Tbar) := by
  have hfi : HasFiniteIntegral ρ (volume.restrict (Ico t1 Tbar)) :=
    ((hρ.integrableOn_Icc (a := t1) (b := Tbar)).mono_set Ico_subset_Icc_self).hasFiniteIntegral
  have h2 := isFiniteMeasure_withDensity_ofReal hfi
  constructor
  rw [Lam, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
    measure_lt_top _ _⟩

lemma Lam_null (p : ℝ) (ρ : ℝ → ℝ) (t1 Tbar : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (h0 : (0:ℝ) ∉ S) (hI : S ∩ Ico t1 Tbar = ∅) : Lam p ρ t1 Tbar S = 0 := by
  rw [Lam, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hS,
    withDensity_apply _ hS, Measure.restrict_restrict hS, hI]
  simp [h0]

lemma Lam_int_Iio {p : ℝ} (hp : 0 ≤ p) {ρ : ℝ → ℝ} (hρc : Continuous ρ) {t1 Tbar : ℝ}
    (hT1 : t1 ≤ Tbar) (hρ : ∀ s ∈ Icc t1 Tbar, 0 ≤ ρ s) (g : ℝ → ℝ)
    (hg : Integrable g (Lam p ρ t1 Tbar)) {t : ℝ} (htT : t ≤ Tbar) :
    ∫ s in Iio t, g s ∂(Lam p ρ t1 Tbar) =
      (if 0 < t then p * g 0 else 0) + ∫ s in t1..max t t1, g s * ρ s := by
  unfold Lam at hg ⊢
  have hg' := integrable_add_measure.1 hg
  rw [Measure.restrict_add, integral_add_measure hg'.1.restrict hg'.2.restrict]
  congr 1
  · rw [Measure.restrict_smul, restrict_dirac' measurableSet_Iio]
    by_cases h : 0 < t
    · have h0 : (0:ℝ) ∈ Iio t := h
      rw [if_pos h0, if_pos h, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp,
        smul_eq_mul]
    · have h0 : (0:ℝ) ∉ Iio t := h
      rw [if_neg h0, if_neg h, smul_zero, integral_zero_measure]
  · rw [restrict_withDensity measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio t ∩ Ico t1 Tbar = Ico t1 (max t t1) := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ico, lt_max_iff]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, Or.inl h1⟩
      · rintro ⟨h2, h1 | h1⟩
        · exact ⟨h1, h2, lt_of_lt_of_le h1 htT⟩
        · exact absurd h1 (not_lt.2 h2)
    rw [hset, integral_withDensity_eq_integral_toReal_smul (hρc.measurable.ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_max_right _ _)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (le_max_right _ _)] at hs
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hρ s ⟨hs.1, hs.2.trans (max_le htT hT1)⟩)]
    ring

/-! ## The subgradient selection `γ` -/

/-- `γ(τ) = δ_L − τ` for `τ ∈ [0, t1) ∪ {0}`, `δ_R − τ` for `τ ∈ [t1, Tbar]` (otherwise `0`). -/
noncomputable def gam (t1 Tbar τ : ℝ) (b : Bool) : ℝ :=
  if τ ∈ Ico 0 t1 ∪ {0} then (if b then -τ else 1 - τ)
  else if τ ∈ Icc t1 Tbar then (if b then 1 - τ else -τ) else 0

lemma gam_L {t1 Tbar τ : ℝ} (h : τ ∈ Ico 0 t1 ∪ {0}) :
    gam t1 Tbar τ true = -τ ∧ gam t1 Tbar τ false = 1 - τ := by
  simp only [gam, if_pos h]; simp

lemma gam_R {t1 Tbar τ : ℝ} (h1 : τ ∉ Ico 0 t1 ∪ {0}) (h2 : τ ∈ Icc t1 Tbar) :
    gam t1 Tbar τ true = 1 - τ ∧ gam t1 Tbar τ false = -τ := by
  simp only [gam, if_neg h1, if_pos h2]; simp

lemma gam_meas (t1 Tbar : ℝ) (b : Bool) : Measurable (fun τ => gam t1 Tbar τ b) := by
  unfold gam
  exact Measurable.ite (measurableSet_Ico.union (measurableSet_singleton 0))
    (Measurable.ite (MeasurableSet.const _) (by fun_prop) (by fun_prop))
    (Measurable.ite measurableSet_Icc
      (Measurable.ite (MeasurableSet.const _) (by fun_prop) (by fun_prop)) measurable_const)

lemma gam_bound {t1 Tbar : ℝ} (ht1 : 0 ≤ t1) (hT : t1 ≤ Tbar) (τ : ℝ) (b : Bool) :
    |gam t1 Tbar τ b| ≤ 1 + Tbar := by
  have hT0 : 0 ≤ Tbar := ht1.trans hT
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ Tbar → |-x| ≤ 1 + Tbar ∧ |1 - x| ≤ 1 + Tbar :=
    fun x h0 h1 => ⟨by rw [abs_le]; constructor <;> linarith,
      by rw [abs_le]; constructor <;> linarith⟩
  by_cases h1 : τ ∈ Ico 0 t1 ∪ {0}
  · have hτ : 0 ≤ τ ∧ τ ≤ Tbar := by
      rcases h1 with h | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · rw [mem_singleton_iff] at h; subst h; exact ⟨le_rfl, hT0⟩
    obtain ⟨hT', hF'⟩ := gam_L (Tbar := Tbar) h1
    cases b
    · rw [hF']; exact (key τ hτ.1 hτ.2).2
    · rw [hT']; exact (key τ hτ.1 hτ.2).1
  · by_cases h2 : τ ∈ Icc t1 Tbar
    · obtain ⟨hT', hF'⟩ := gam_R h1 h2
      cases b
      · rw [hF']; exact (key τ (ht1.trans h2.1) h2.2).1
      · rw [hT']; exact (key τ (ht1.trans h2.1) h2.2).2
    · simp only [gam, if_neg h1, if_neg h2, abs_zero]; linarith

lemma int_gam {hl1 : ℝ → ℝ} (hc : ContinuousOn hl1 (Ici 0)) (hr1 : ℝ → ℝ) {t1 t2 Tbar u : ℝ}
    (ht1 : 0 ≤ t1) (hu : t1 ≤ u) (huT : u ≤ Tbar) :
    (∫ s in t1..u, gam t1 Tbar s true * lam hl1 hr1 t2 s) =
        (∫ s in t1..u, lam hl1 hr1 t2 s) - ∫ s in t1..u, s * lam hl1 hr1 t2 s ∧
    (∫ s in t1..u, gam t1 Tbar s false * lam hl1 hr1 t2 s) =
        -∫ s in t1..u, s * lam hl1 hr1 t2 s := by
  have hR : ∀ s ∈ uIoc t1 u, gam t1 Tbar s true = 1 - s ∧ gam t1 Tbar s false = -s := by
    intro s hs
    rw [uIoc_of_le hu] at hs
    refine gam_R ?_ ⟨hs.1.le, hs.2.trans huT⟩
    rintro (h | h)
    · exact absurd h.2 (not_lt.2 hs.1.le)
    · rw [mem_singleton_iff] at h; linarith [hs.1]
  have hl := lam_cont hc hr1 t2
  constructor
  · have hi1 : IntervalIntegrable (fun s => lam hl1 hr1 t2 s) volume t1 u :=
      hl.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => s * lam hl1 hr1 t2 s) volume t1 u :=
      (continuous_id.mul hl).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    apply intervalIntegral.integral_congr_ae
    exact Filter.Eventually.of_forall (fun s hs => by rw [(hR s hs).1]; ring)
  · rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    exact Filter.Eventually.of_forall (fun s hs => by rw [(hR s hs).2]; ring)

/-! ## The binary model: homogeneous extension, subgradients, `ell` -/

lemma Uhom_pos (Tbar μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) (x : Bool → ℝ) (t : ℝ)
    (hx : 0 < x true + x false ∨ (x true = 0 ∧ x false = 0)) :
    (model Tbar μ0 vl vr hl hr).Uhom x t = max (x true) (x false) - (x true + x false) * t := by
  unfold Model.Uhom
  rw [Fintype.sum_bool]
  rcases hx with hS | ⟨h1, h2⟩
  · rw [if_neg hS.ne']
    show (x true + x false) *
      (max (((x true + x false)⁻¹ • x) true) (((x true + x false)⁻¹ • x) false) - t) = _
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_max_of_nonneg _ _ (inv_nonneg.2 hS.le), mul_sub, ← mul_assoc,
      mul_inv_cancel₀ hS.ne', one_mul]
  · rw [h1, h2]; simp

lemma subgrad_of (M : Model Bool) (x : Bool → ℝ) (t : ℝ) (g : Bool → ℝ)
    (hx : M.Uhom x t = g ⬝ᵥ x) (hy : ∀ y : Bool → ℝ, (∀ θ, 0 ≤ y θ) → g ⬝ᵥ y ≤ M.Uhom y t) :
    M.IsHomSubgrad x t g := by
  intro y hy0
  rw [dotProduct_sub, hx]
  linarith [hy y hy0]

lemma nonneg_cases (y : Bool → ℝ) (hy : ∀ θ, 0 ≤ y θ) :
    0 < y true + y false ∨ (y true = 0 ∧ y false = 0) := by
  by_cases h : y true + y false = 0
  · right; constructor <;> linarith [hy true, hy false]
  · left; exact lt_of_le_of_ne (add_nonneg (hy true) (hy false)) (Ne.symm h)

lemma subgrad_L (Tbar μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) (x : Bool → ℝ) (τ : ℝ) (g : Bool → ℝ)
    (hgT : g true = -τ) (hgF : g false = 1 - τ)
    (hx : 0 < x true + x false ∨ (x true = 0 ∧ x false = 0)) (hdom : x true ≤ x false) :
    (model Tbar μ0 vl vr hl hr).IsHomSubgrad x τ g := by
  apply subgrad_of
  · rw [Uhom_pos _ _ _ _ _ _ x τ hx, max_eq_right hdom]
    simp only [dotProduct, Fintype.sum_bool, hgT, hgF]; ring
  · intro y hy
    rw [Uhom_pos _ _ _ _ _ _ y τ (nonneg_cases y hy)]
    simp only [dotProduct, Fintype.sum_bool, hgT, hgF]
    nlinarith [le_max_right (y true) (y false)]

lemma subgrad_R (Tbar μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) (x : Bool → ℝ) (τ : ℝ) (g : Bool → ℝ)
    (hgT : g true = 1 - τ) (hgF : g false = -τ)
    (hx : 0 < x true + x false ∨ (x true = 0 ∧ x false = 0)) (hdom : x false ≤ x true) :
    (model Tbar μ0 vl vr hl hr).IsHomSubgrad x τ g := by
  apply subgrad_of
  · rw [Uhom_pos _ _ _ _ _ _ x τ hx, max_eq_left hdom]
    simp only [dotProduct, Fintype.sum_bool, hgT, hgF]; ring
  · intro y hy
    rw [Uhom_pos _ _ _ _ _ _ y τ (nonneg_cases y hy)]
    simp only [dotProduct, Fintype.sum_bool, hgT, hgF]
    nlinarith [le_max_left (y true) (y false)]

lemma ell_eval (Tbar μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) (Λ : Measure ℝ) (γ : ℝ → Bool → ℝ)
    (m t : ℝ) :
    (model Tbar μ0 vl vr hl hr).ell Λ γ (bvec m) t =
      (if 1/2 < m then vr + hr t else if m < 1/2 then vl + hl t else max (vr + hr t) (vl + hl t)) +
        cdf Λ t * (max m (1 - m) - t) -
        ((∫ s in Iio t, γ s true ∂Λ) * m + (∫ s in Iio t, γ s false ∂Λ) * (1 - m)) := by
  simp only [Model.ell, dotProduct, Fintype.sum_bool]
  rfl

lemma foc_arith (m t vl vr hlt hrt Ψ1 e Rf Sf aL : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (he : e * t = Ψ1 * t) (he1 : e ≤ Ψ1) (hR : 0 ≤ Rf) (hΨ : 0 ≤ Ψ1)
    (hA : vl + hlt - (Ψ1 + Rf) * t + Sf + Rf ≤ aL)
    (hB : vr + hrt - (Ψ1 + Rf) * t + Sf - Ψ1 ≤ aL) :
    (if 1/2 < m then vr + hrt else if m < 1/2 then vl + hlt else max (vr + hrt) (vl + hlt)) +
      (e + Rf) * (max m (1 - m) - t) - ((Rf - Sf) * m + (e - Sf) * (1 - m)) ≤
        aL + 2 * Ψ1 * m := by
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 he1) (by linarith : (0:ℝ) ≤ 2 * m - 1)]
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_nonneg hR hm0, mul_nonneg hΨ hm0]
  · have hm : m = 1/2 := by linarith [not_lt.1 h1, not_lt.1 h2]
    subst hm
    rw [show max (1/2:ℝ) (1 - 1/2) = 1/2 by norm_num]
    have h3 : max (vr + hrt) (vl + hlt) ≤ aL + Ψ1 + (Ψ1 + Rf) * t - Sf :=
      max_le (by linarith) (by linarith)
    nlinarith

lemma foc_eqL (t vl vr hlt hrt Ψ1 e Rf Sf aL : ℝ) (he : e * t = Ψ1 * t)
    (hA : vl + hlt - (Ψ1 + Rf) * t + Sf + Rf = aL) :
    (if 1/2 < (0:ℝ) then vr + hrt else if (0:ℝ) < 1/2 then vl + hlt
        else max (vr + hrt) (vl + hlt)) +
      (e + Rf) * (max 0 (1 - 0) - t) - ((Rf - Sf) * 0 + (e - Sf) * (1 - 0)) =
        aL + 2 * Ψ1 * 0 := by
  rw [if_neg (by norm_num), if_pos (by norm_num), max_eq_right (by norm_num)]
  linarith

lemma foc_eqR (m t vl vr hlt hrt Ψ1 e Rf Sf aL : ℝ) (hm : 1/2 < m) (he : e = Ψ1)
    (hB : vr + hrt - (Ψ1 + Rf) * t + Sf - Ψ1 = aL) :
    (if 1/2 < m then vr + hrt else if m < 1/2 then vl + hlt else max (vr + hrt) (vl + hlt)) +
      (e + Rf) * (max m (1 - m) - t) - ((Rf - Sf) * m + (e - Sf) * (1 - m)) =
        aL + 2 * Ψ1 * m := by
  rw [if_pos hm, max_eq_left (by linarith)]
  subst he
  linear_combination hB

/-! ## Standing assumptions of the modified model and the transfer of optimality -/

lemma simplex_bounds {x : Bool → ℝ} (hx : x ∈ stdSimplex ℝ Bool) :
    0 ≤ x true ∧ 0 ≤ x false ∧ x true + x false = 1 := by
  obtain ⟨h0, h1⟩ := hx
  rw [Fintype.sum_bool] at h1
  exact ⟨h0 true, h0 false, h1⟩

lemma standing (Tbar μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) (hT : 0 < Tbar) (hμ0 : 0 ≤ μ0)
    (hμ1 : μ0 ≤ 1) (hlc : Continuous hl) (hrc : Continuous hr) (K : ℝ)
    (hK : ∀ t ∈ Icc 0 Tbar, |hl t| ≤ K ∧ |hr t| ≤ K) :
    (model Tbar μ0 vl vr hl hr).Standing where
  Tbar_pos := hT
  prior_mem := by
    refine ⟨fun b => ?_, ?_⟩
    · cases b
      · show 0 ≤ 1 - μ0; linarith
      · show 0 ≤ μ0; exact hμ0
    · show ∑ b, bvec μ0 b = 1
      rw [Fintype.sum_bool]; simp [bvec]
  U_bdd := by
    refine ⟨1 + Tbar, fun p hp => ?_⟩
    obtain ⟨h0, h1, h2⟩ := simplex_bounds hp.1
    have ht : p.2 ∈ Icc 0 Tbar := hp.2
    show |max (p.1 true) (p.1 false) - p.2| ≤ 1 + Tbar
    have hm1 : max (p.1 true) (p.1 false) ≤ 1 := max_le (by linarith) (by linarith)
    have hm0 : 0 ≤ max (p.1 true) (p.1 false) := le_max_of_le_left h0
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  V_bdd := by
    refine ⟨|vl| + |vr| + K, fun p hp => ?_⟩
    have ht : p.2 ∈ Icc 0 Tbar := hp.2
    obtain ⟨hlK, hrK⟩ := hK p.2 ht
    rw [abs_le] at hlK hrK
    have a1 := neg_abs_le vl; have a2 := le_abs_self vl
    have a3 := neg_abs_le vr; have a4 := le_abs_self vr
    show |(if 1 / 2 < p.1 true then vr + hr p.2 else if p.1 true < 1 / 2 then vl + hl p.2
      else max (vr + hr p.2) (vl + hl p.2))| ≤ |vl| + |vr| + K
    have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0 ⟨le_rfl, hT.le⟩).1
    split_ifs
    · rw [abs_le]; constructor <;> linarith [hrK.1, hrK.2, abs_nonneg vl]
    · rw [abs_le]; constructor <;> linarith [hlK.1, hlK.2, abs_nonneg vr]
    · rw [abs_le]; constructor
      · linarith [le_max_left (vr + hr p.2) (vl + hl p.2), hrK.1, abs_nonneg vl]
      · exact max_le (by linarith [hrK.2, abs_nonneg vl]) (by linarith [hlK.2, abs_nonneg vr])
  U_meas := by
    show Measurable (fun p : (Bool → ℝ) × ℝ => max (p.1 true) (p.1 false) - p.2)
    fun_prop
  V_meas := by
    have hlm := hlc.measurable
    have hrm := hrc.measurable
    show Measurable (fun p : (Bool → ℝ) × ℝ =>
      if 1 / 2 < p.1 true then vr + hr p.2 else if p.1 true < 1 / 2 then vl + hl p.2
      else max (vr + hr p.2) (vl + hl p.2))
    refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
      (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) ?_)
    exact Measurable.max (by fun_prop) (by fun_prop)
  U_convex := by
    intro t _
    refine ⟨convex_stdSimplex ℝ Bool, fun x _ y _ a b ha hb hab => ?_⟩
    show max ((a • x + b • y) true) ((a • x + b • y) false) - t ≤
      a • (max (x true) (x false) - t) + b • (max (y true) (y false) - t)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : max (a * x true + b * y true) (a * x false + b * y false) ≤
        a * max (x true) (x false) + b * max (y true) (y false) :=
      max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
    have h2 : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
    nlinarith
  U_antitone := by
    intro μ _ a _ b _ hab
    show max (μ true) (μ false) - b ≤ max (μ true) (μ false) - a
    linarith

lemma Vint_eq (Tbar μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) (g : Measure ((Bool → ℝ) × ℝ))
    (hg : (model Tbar μ0 vl vr hl hr).InDeltaMu0 g) :
    ∫ p, (model Tbar μ0 vl vr hl hr).V p.1 p.2 ∂g =
      ∫ p, (model Tbar μ0 vl vr (ext hl) (ext hr)).V p.1 p.2 ∂g := by
  apply integral_congr_ae
  have h : ∀ᵐ p ∂g, p ∈ (model Tbar μ0 vl vr hl hr).D := by
    rw [ae_iff]; exact hg.2.1
  filter_upwards [h] with p hp
  have h0 : 0 ≤ p.2 := hp.2.1
  show (if 1 / 2 < p.1 true then vr + hr p.2 else if p.1 true < 1 / 2 then vl + hl p.2
      else max (vr + hr p.2) (vl + hl p.2)) =
    (if 1 / 2 < p.1 true then vr + ext hr p.2 else if p.1 true < 1 / 2 then vl + ext hl p.2
      else max (vr + ext hr p.2) (vl + ext hl p.2))
  rw [ext_eq hl h0, ext_eq hr h0]

lemma mono_bounds {Tbar : ℝ} (h : ℝ → ℝ) (hm : StrictMonoOn h (Ici 0)) (h0 : h 0 = 0) :
    ∀ t ∈ Icc 0 Tbar, 0 ≤ h t ∧ h t ≤ h Tbar := by
  intro t ht
  refine ⟨?_, hm.monotoneOn ht.1 (ht.1.trans ht.2) ht.2⟩
  have := hm.monotoneOn (Set.mem_Ici.2 (le_refl (0:ℝ))) ht.1 ht.1
  rwa [h0] at this

/-! ## Sufficiency in Theorem 2 -/

theorem t2_suff (Tbar μ0 vl vr t1 t2 : ℝ) (hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ)
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) (hv : vl ≤ vr)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 < Binary.muStarInv μ0 t1)
    (hT : t2 < Tbar) :
    vr - vl + (hr t2 - hl t2) = hr1 t2 → (hl1 t1 ≤ Binary.psiL hl1 hr1 t1 t2 ∧
      (0 < t1 → Binary.psiL hl1 hr1 t1 t2 = hl1 t1)) → (hl2 t1 * t1 ≤ 0 ∧ hr2 t2 ≤ hr1 t2 - hl1 t2) →
      ((∀ t, 0 ≤ t → t < t1 → hl2 t ≤ 0 ∧ hr2 t ≤ 0) ∧
        ∀ t, t1 ≤ t → t ≤ Tbar →
          max (hr2 t) 0 ≤ derivWithin (fun s => Binary.psiL hl1 hr1 s t2) (Ici t) t - hl1 t) →
      (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 t1 t2) := by
  intro ha hb _hc hd
  obtain ⟨hd1, hd2⟩ := hd
  have hμ0 := hE.prior_pos
  have hμ1 := hE.prior_lt
  have hT1 : t1 < Tbar := by linarith
  have hTpos : 0 < Tbar := by linarith
  have ht2p : 0 < t2 := by linarith
  have hlc : ContinuousOn hl (Ici 0) := contOn_of_deriv hE.hl_deriv
  have hrc : ContinuousOn hr (Ici 0) := contOn_of_deriv hE.hr_deriv
  have hl1c : ContinuousOn hl1 (Ici 0) := contOn_of_deriv hE.hl1_deriv
  have hl1nn : ∀ t, 0 ≤ t → 0 ≤ hl1 t := fun t ht =>
    deriv_nonneg_of_mono hE.hl_mono hE.hl_deriv ht
  have hpsi1 : psiL hl1 hr1 t1 t2 = Psi hl1 hr1 t2 t1 := psiL_eq hl1 hr1 ht2p.le ht1
  have hΨ1 : 0 ≤ Psi hl1 hr1 t2 t1 := by rw [← hpsi1]; linarith [hb.1, hl1nn t1 ht1]
  have hlamd : ∀ s ∈ Icc t1 Tbar, hr2 s ≤ lam hl1 hr1 t2 s ∧ 0 ≤ lam hl1 hr1 t2 s := by
    intro s hs
    have h0 : 0 ≤ s := ht1.trans hs.1
    have := hd2 s hs.1 hs.2
    rw [derivWithin_psiL hl1c hr1 ht2p.le h0] at this
    have h1 := hl1nn s h0
    constructor
    · linarith [le_max_left (hr2 s) 0]
    · linarith [le_max_right (hr2 s) 0]
  obtain ⟨hAle, hAeq, hBle, hBeq⟩ := AB_facts Tbar vl vr t1 t2 hl hr hl1 hr1 hl2 hr2 ht1 ht12 hT
    hE.hl_deriv hE.hr_deriv hE.hl1_deriv hE.hr1_deriv ha
    (fun h => by rw [← hpsi1]; exact hb.2 h) hd1 (fun s hs => (hlamd s hs).1)
  -- the objects
  set Ψ1 := Psi hl1 hr1 t2 t1 with hΨ1def
  set M' := model Tbar μ0 vl vr (ext hl) (ext hr) with hM'
  set f := fL μ0 t1 t2 with hf
  set Λ := Lam Ψ1 (lam hl1 hr1 t2) t1 Tbar with hΛ
  set γ := gam t1 Tbar with hγ
  set aL := vl + hl t1 - Ψ1 * t1 with haL
  set a : Bool → ℝ := fun b => if b then aL + 2 * Ψ1 else aL with ha_def
  have hlamc := lam_cont hl1c hr1 t2
  have hΛfin : IsFiniteMeasure Λ := Lam_finite Ψ1 hlamc t1 Tbar
  have hint : ∀ g : ℝ → ℝ, Measurable g → ∀ K, (∀ s, |g s| ≤ K) → Integrable g Λ :=
    fun g hg K hK => Integrable.of_bound hg.aestronglyMeasurable K
      (ae_of_all _ (fun s => by rw [Real.norm_eq_abs]; exact hK s))
  have hγint : ∀ b, Integrable (fun s => γ s b) Λ := fun b =>
    hint _ (gam_meas t1 Tbar b) _ (fun s => gam_bound ht1 hT1.le s b)
  have hlamnn : ∀ s ∈ Icc t1 Tbar, 0 ≤ lam hl1 hr1 t2 s := fun s hs => (hlamd s hs).2
  have hcdf : ∀ t, t ≤ Tbar → cdf Λ t = (if 0 < t then Ψ1 else 0) + RF hl1 hr1 t1 t2 t := by
    intro t htT
    have h1 : ∫ s in Iio t, (1:ℝ) ∂Λ = cdf Λ t := by
      rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
    rw [← h1, Lam_int_Iio hΨ1 hlamc hT1.le hlamnn _ (integrable_const _) htT]
    simp only [mul_one, one_mul, RF]
  have hGT : ∀ t, t ≤ Tbar →
      ∫ s in Iio t, γ s true ∂Λ = RF hl1 hr1 t1 t2 t - SF hl1 hr1 t1 t2 t := by
    intro t htT
    rw [Lam_int_Iio hΨ1 hlamc hT1.le hlamnn _ (hγint true) htT,
      (int_gam hl1c hr1 ht1 (le_max_right t t1) (max_le htT hT1.le)).1, hγ,
      (gam_L (Tbar := Tbar) (show (0:ℝ) ∈ Ico 0 t1 ∪ {0} from Or.inr rfl)).1]
    simp [RF, SF]
  have hGF : ∀ t, t ≤ Tbar →
      ∫ s in Iio t, γ s false ∂Λ = (if 0 < t then Ψ1 else 0) - SF hl1 hr1 t1 t2 t := by
    intro t htT
    rw [Lam_int_Iio hΨ1 hlamc hT1.le hlamnn _ (hγint false) htT,
      (int_gam hl1c hr1 ht1 (le_max_right t t1) (max_le htT hT1.le)).2, hγ,
      (gam_L (Tbar := Tbar) (show (0:ℝ) ∈ Ico 0 t1 ∪ {0} from Or.inr rfl)).2]
    simp only [SF]; split_ifs <;> ring
  have hell : ∀ m t, t ∈ Icc 0 Tbar → M'.ell Λ γ (bvec m) t =
      (if 1/2 < m then vr + hr t else if m < 1/2 then vl + hl t else max (vr + hr t) (vl + hl t)) +
      ((if 0 < t then Ψ1 else 0) + RF hl1 hr1 t1 t2 t) * (max m (1 - m) - t) -
      ((RF hl1 hr1 t1 t2 t - SF hl1 hr1 t1 t2 t) * m +
        ((if 0 < t then Ψ1 else 0) - SF hl1 hr1 t1 t2 t) * (1 - m)) := by
    intro m t ht
    rw [ell_eval, hcdf t ht.2, hGT t ht.2, hGF t ht.2, ext_eq hl ht.1, ext_eq hr ht.1]
  have hadot : ∀ m, a ⬝ᵥ bvec m = aL + 2 * Ψ1 * m := by
    intro m
    simp only [dotProduct, Fintype.sum_bool]
    show (aL + 2 * Ψ1) * m + aL * (1 - m) = _
    ring
  have he : ∀ t, 0 ≤ t → (if 0 < t then Ψ1 else 0) * t = Ψ1 * t := by
    intro t ht
    split_ifs with h
    · rfl
    · have : t = 0 := le_antisymm (not_lt.1 h) ht
      subst this; simp
  have heLe : ∀ t : ℝ, (if 0 < t then Ψ1 else 0) ≤ Ψ1 := by
    intro t; split_ifs <;> linarith
  have hRF : ∀ t ∈ Icc 0 Tbar, 0 ≤ RF hl1 hr1 t1 t2 t := by
    intro t ht
    exact intervalIntegral.integral_nonneg (le_max_right _ _)
      (fun s hs => hlamnn s ⟨hs.1, hs.2.trans (max_le ht.2 hT1.le)⟩)
  -- properties of `f^ℓ` in the modified model
  obtain ⟨hfeas, hcb1, hcb2, hcb3, hsl1, hsl2, hsupp, -⟩ :=
    fL_props Tbar μ0 vl vr t1 t2 (ext hl) (ext hr) hμ0 hμ1 ht1 ht12 ht1μ ht2.le hT.le
      (ext_cont hlc).continuousOn
  -- standing assumptions
  have hstand : M'.Standing := by
    refine standing Tbar μ0 vl vr (ext hl) (ext hr) hTpos hμ0.le (by linarith) (ext_cont hlc)
      (ext_cont hrc) (hl Tbar + hr Tbar) ?_
    intro t ht
    rw [ext_eq hl ht.1, ext_eq hr ht.1]
    obtain ⟨l0, l1⟩ := mono_bounds hl hE.hl_mono hE.hl_zero t ht
    obtain ⟨r0, r1⟩ := mono_bounds hr hE.hr_mono hE.hr_zero t ht
    rw [abs_of_nonneg l0, abs_of_nonneg r0]
    constructor <;> linarith
  -- the multiplier
  have hmult : M'.IsMultiplier Λ := by
    refine ⟨hΛfin, ?_⟩
    show Λ (Ico 0 Tbar)ᶜ = 0
    apply Lam_null _ _ _ _ measurableSet_Ico.compl
    · simp only [mem_compl_iff, not_not]; exact ⟨le_rfl, hTpos⟩
    · ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_Ico, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩; exact h1 ⟨ht1.trans h2, h3⟩
  -- the selection
  have hsel : M'.IsSelection f Λ γ := by
    refine ⟨hγint, ?_⟩
    intro τ hτ
    have hτ' : τ ∈ Ico 0 Tbar := hτ
    by_cases hL : τ ∈ Ico 0 t1 ∪ {0}
    · obtain ⟨hgT, hgF⟩ := gam_L (Tbar := Tbar) hL
      by_cases hτ1 : τ < t1
      · rw [hcb1 τ hτ1]
        refine subgrad_L _ _ _ _ _ _ _ τ _ hgT hgF (Or.inl ?_) ?_
        · show 0 < μ0 + (1 - μ0); linarith
        · show μ0 ≤ 1 - μ0; linarith
      · have hτ0 : τ = 0 := by
          rcases hL with h | h
          · exact absurd h.2 hτ1
          · exact h
        have ht10 : t1 = 0 := le_antisymm (by rw [hτ0] at hτ1; exact not_lt.1 hτ1) ht1
        rw [hcb2 τ (by linarith) (by linarith)]
        refine subgrad_L _ _ _ _ _ _ _ τ _ hgT hgF (Or.inl ?_) ?_
        · show 0 < μ0 + ((2 * μ0 - t1) * exp (t1 - τ) - μ0)
          rw [hτ0, ht10]; simp only [sub_self, sub_zero, Real.exp_zero, mul_one]; linarith
        · show μ0 ≤ (2 * μ0 - t1) * exp (t1 - τ) - μ0
          rw [hτ0, ht10]; simp only [sub_self, sub_zero, Real.exp_zero, mul_one]; linarith
    · have hτ1 : t1 ≤ τ := by
        by_contra h; push Not at h; exact hL (Or.inl ⟨hτ'.1, h⟩)
      obtain ⟨hgT, hgF⟩ := gam_R hL ⟨hτ1, hτ'.2.le⟩
      by_cases hτ2 : τ < t2
      · rw [hcb2 τ hτ1 hτ2]
        have hc : 0 < 2 * μ0 - t1 := by linarith
        have hexp : exp (t1 - τ) ≤ 1 := by
          have := Real.exp_le_exp.2 (show t1 - τ ≤ 0 by linarith); rwa [Real.exp_zero] at this
        have hexp0 : 0 < exp (t1 - τ) := Real.exp_pos _
        refine subgrad_R _ _ _ _ _ _ _ τ _ hgT hgF (Or.inl ?_) ?_
        · show 0 < μ0 + ((2 * μ0 - t1) * exp (t1 - τ) - μ0); nlinarith
        · show (2 * μ0 - t1) * exp (t1 - τ) - μ0 ≤ μ0; nlinarith
      · rw [hcb3 τ (not_lt.1 hτ2)]
        exact subgrad_R _ _ _ _ _ _ _ τ _ hgT hgF (Or.inr ⟨rfl, rfl⟩) le_rfl
  -- the first-order condition
  have hmu : 1/2 < muStar μ0 t1 t2 := by
    have hc : 0 < 2 * μ0 - t1 := by linarith
    have hq : 1/2 ≤ μ0 / (2 * μ0 - t1) := by rw [le_div_iff₀ hc]; linarith
    have hex : 1 < exp (t2 - t1) := by
      have := Real.add_one_lt_exp (show t2 - t1 ≠ 0 by linarith); linarith
    unfold muStar; nlinarith
  have hfoc : M'.FOC f Λ γ a := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, t⟩ ⟨hx, ht⟩
      have ht' : t ∈ Icc 0 Tbar := ht
      obtain ⟨h0, h1, h2⟩ := simplex_bounds hx
      have hxe : x = bvec (x true) := by
        funext b; cases b
        · show x false = 1 - x true; linarith
        · rfl
      show M'.ell Λ γ x t ≤ a ⬝ᵥ x
      rw [hxe, hell _ _ ht', hadot]
      exact foc_arith _ _ _ _ _ _ _ _ _ _ _ h0 (by linarith) (he t ht'.1) (heLe t) (hRF t ht') hΨ1
        (hAle t ht') (hBle t ht')
    · intro p hp
      rcases hsupp p hp with ⟨h1, h2⟩ | h1
      · obtain ⟨x, t⟩ := p
        have h1' : x = bvec 0 := h1
        have h2' : t ∈ Icc t1 t2 := h2
        have ht' : t ∈ Icc 0 Tbar := ⟨ht1.trans h2'.1, h2'.2.trans hT.le⟩
        show M'.ell Λ γ x t = a ⬝ᵥ x
        rw [h1', hell _ _ ht', hadot]
        exact foc_eqL _ _ _ _ _ _ _ _ _ _ (he t ht'.1) (hAeq t ⟨h2'.1, ht'.2⟩)
      · subst h1
        show M'.ell Λ γ (bvec (muStar μ0 t1 t2)) t2 = a ⬝ᵥ bvec (muStar μ0 t1 t2)
        rw [hell _ _ ⟨ht2p.le, hT.le⟩, hadot]
        exact foc_eqR _ _ _ _ _ _ _ _ _ _ _ hmu (if_pos ht2p) hBeq
  -- complementary slackness
  have hnull : M'.slack f =ᵐ[Λ] 0 := by
    have hS : Λ (Iio 0 ∪ Ioo 0 t1) = 0 := by
      apply Lam_null _ _ _ _ (measurableSet_Iio.union measurableSet_Ioo)
      · simp
      · ext x
        simp only [mem_inter_iff, mem_union, mem_Iio, mem_Ioo, mem_Ico, mem_empty_iff_false,
          iff_false]
        rintro ⟨h | h, h2⟩
        · linarith [h2.1]
        · linarith [h.2, h2.1]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hS
    intro t ht
    have ht' : M'.slack f t ≠ 0 := ht
    by_contra hcon
    simp only [mem_union, mem_Iio, mem_Ioo, not_or, not_and, not_lt] at hcon
    apply ht'
    rcases eq_or_lt_of_le hcon.1 with h0 | h0
    · subst h0
      by_cases ht10 : 0 < t1
      · rw [hsl1 0 le_rfl ht10]
      · exact hsl2 0 (not_lt.1 ht10)
    · exact hsl2 t (hcon.2 h0)
  have hcs : M'.ComplSlack f Λ := by
    refine ⟨(integrable_zero ℝ ℝ Λ).congr hnull.symm, ?_⟩
    unfold Model.lagrangian
    rw [integral_congr_ae hnull]
    simp
  -- Theorem 1 (sufficiency) for the modified model, and transfer
  have hsol' := theorem_1_sufficiency M' hstand f Λ a γ hfeas.1 hmult hsel hfoc hfeas.2 hcs
  refine ⟨hsol'.1, fun f' hf' => ?_⟩
  rw [Vint_eq Tbar μ0 vl vr hl hr f' hf'.1, Vint_eq Tbar μ0 vl vr hl hr f hsol'.1.1]
  exact hsol'.2 f' hf'

end T2S

open PersuasionStopping in
theorem solution (Tbar μ0 vl vr t1 t2 : ℝ) (hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ)
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) (hv : vl ≤ vr)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 < Binary.muStarInv μ0 t1)
    (hT : t2 < Tbar) :
    ((Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 t1 t2) →
      vr - vl + (hr t2 - hl t2) = hr1 t2 ∧
      (hl1 t1 ≤ Binary.psiL hl1 hr1 t1 t2 ∧ (0 < t1 → Binary.psiL hl1 hr1 t1 t2 = hl1 t1)) ∧
      (hl2 t1 * t1 ≤ 0 ∧ hr2 t2 ≤ hr1 t2 - hl1 t2)) ∧
    (vr - vl + (hr t2 - hl t2) = hr1 t2 → (hl1 t1 ≤ Binary.psiL hl1 hr1 t1 t2 ∧ (0 < t1 → Binary.psiL hl1 hr1 t1 t2 = hl1 t1)) → (hl2 t1 * t1 ≤ 0 ∧ hr2 t2 ≤ hr1 t2 - hl1 t2) →
      ((∀ t, 0 ≤ t → t < t1 → hl2 t ≤ 0 ∧ hr2 t ≤ 0) ∧
        ∀ t, t1 ≤ t → t ≤ Tbar →
          max (hr2 t) 0 ≤ derivWithin (fun s => Binary.psiL hl1 hr1 s t2) (Ici t) t - hl1 t) →
      (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 t1 t2)) :=
  ⟨T2N.t2_nec Tbar μ0 vl vr t1 t2 hl hr hl1 hr1 hl2 hr2 hE hv ht1 ht12 ht1μ ht2 hT,
   T2S.t2_suff Tbar μ0 vl vr t1 t2 hl hr hl1 hr1 hl2 hr2 hE hv ht1 ht12 ht1μ ht2 hT⟩

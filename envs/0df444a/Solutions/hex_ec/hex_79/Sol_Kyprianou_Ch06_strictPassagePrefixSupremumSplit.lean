-- Prove2me | solution 1 for Kyprianou.Ch06.strictPassagePrefixSupremumSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:24:15.604734+00:00
-- url     : https://prove2.me/submissions/8f46072a-110a-42f1-b192-fcd8344de6d6

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Strict passage and the split of a finite prefix supremum on a right-continuous path. -/
theorem solution (f : NNReal → ℝ) (x : ℝ)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hb : ∀ t, BddAbove (f '' Icc 0 t)) :
    let tau : WithTop NNReal := sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
      {u | 0 < u ∧ x < f u})
    (∀ t : NNReal, tau < (t : WithTop NNReal) → x < sSup (f '' Icc 0 t)) ∧
    (∀ t : NNReal, x < sSup (f '' Icc 0 t) → tau ≤ (t : WithTop NNReal)) ∧
    ∀ (s t : NNReal), tau = (s : WithTop NNReal) → s ≤ t →
      x ≤ f s ∧ sSup (f '' Icc 0 t) =
        f s + sSup ((fun u => f (s+u) - f s) '' Icc 0 (t-s)) := by
  dsimp only
  let A : Set (WithTop NNReal) := (fun u : NNReal => (u : WithTop NNReal)) ''
    {u | 0 < u ∧ x < f u}
  let tau := sInf A
  have hle (u : NNReal) (hu : 0 < u) (hx : x < f u) : tau ≤ (u : WithTop NNReal) :=
    sInf_le ⟨u,⟨hu,hx⟩,rfl⟩
  have hnear (s t : NNReal) (hs : tau ≤ (s : WithTop NNReal)) (hst : s < t) :
      ∃ u : NNReal, u < t ∧ 0 < u ∧ x < f u := by
    have hh : tau < (t : WithTop NNReal) := hs.trans_lt (WithTop.coe_lt_coe.mpr hst)
    obtain ⟨_,⟨u,hu,rfl⟩,hut⟩ := sInf_lt_iff.mp hh
    exact ⟨u,WithTop.coe_lt_coe.mp hut,hu.1,hu.2⟩
  have hfrom (u : NNReal) (hx : x < f u) : tau ≤ (u : WithTop NNReal) := by
    by_cases hu : 0 < u
    · exact hle u hu hx
    have he : ∀ᶠ v in nhdsWithin u (Ici u), x < f v :=
      (hr u).tendsto (eventually_gt_nhds hx)
    obtain ⟨eps,heps,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    by_contra! hbad
    have hB : ∃ b : NNReal, u < b ∧ (b : WithTop NNReal) < tau := by
      by_cases ht : tau = ⊤
      · exact ⟨u+1,by simp,ht ▸ WithTop.coe_lt_top _⟩
      · lift tau to NNReal using ht with z hz
        obtain ⟨b,hub,hbz⟩ := exists_between (WithTop.coe_lt_coe.mp hbad)
        exact ⟨b,hub,WithTop.coe_lt_coe.mpr hbz⟩
    obtain ⟨b,hub,hbt⟩ := hB
    have hubr : (u : ℝ) < (b : ℝ) := by exact_mod_cast hub
    obtain ⟨q,hq,hqb⟩ := exists_rat_btwn
      (lt_min (show (u:ℝ) < (u:ℝ)+eps by linarith) hubr)
    have hq0 : 0 < (q:ℝ) := (u.property).trans_lt hq
    let v := Real.toNNReal (q:ℝ)
    have hv : (v:ℝ) = (q:ℝ) := Real.coe_toNNReal _ hq0.le
    have huv : u ≤ v := by exact_mod_cast (show (u:ℝ) ≤ (v:ℝ) by rw [hv];exact hq.le)
    have hvdist : dist v u < eps := by
      rw [NNReal.dist_eq,hv,abs_of_nonneg (sub_nonneg.mpr hq.le)]
      linarith [min_le_left ((u:ℝ)+eps) (b:ℝ)]
    have hvb : v < b := by exact_mod_cast (show (v:ℝ) < (b:ℝ) by rw [hv];exact hqb.trans_le (min_le_right _ _))
    have hvpos : 0 < v := Real.toNNReal_pos.mpr hq0
    exact (not_lt_of_ge (hle v hvpos (hsub ⟨hvdist,huv⟩)))
      ((WithTop.coe_lt_coe.mpr hvb).trans hbt)
  have hnonempty (t : NNReal) : (f '' Icc 0 t).Nonempty := ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨_,⟨u,hu,rfl⟩,hut⟩ := sInf_lt_iff.mp ht
    exact hu.2.trans_le (le_csSup (hb t) ⟨u,⟨zero_le,(WithTop.coe_lt_coe.mp hut).le⟩,rfl⟩)
  · intro t ht
    by_contra! hbad
    apply (not_lt_of_ge (csSup_le (hnonempty t) ?_)) ht
    rintro _ ⟨u,hu,rfl⟩
    by_contra! hx
    exact (not_lt_of_ge ((hfrom u hx).trans (WithTop.coe_le_coe.mpr hu.2))) hbad
  · intro s t hs hst
    change tau = (s : WithTop NNReal) at hs
    have hval : x ≤ f s := by
      by_contra! hlt
      have he : ∀ᶠ v in nhdsWithin s (Ici s), f v < x :=
        (hr s).tendsto (eventually_lt_nhds hlt)
      obtain ⟨eps,heps,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
      let b := s + Real.toNNReal eps
      have hsb : s < b := lt_add_of_pos_right _ (Real.toNNReal_pos.mpr heps)
      obtain ⟨u,hub,hupos,hux⟩ := hnear s b hs.le hsb
      have hsu : s ≤ u := by
        have h := hle u hupos hux
        rw [hs] at h
        exact WithTop.coe_le_coe.mp h
      have hd : dist u s < eps := by
        rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu))]
        have hh : (u:ℝ) < (b:ℝ) := NNReal.coe_lt_coe.mpr hub
        change (u:ℝ) < (s:ℝ) + (Real.toNNReal eps:ℝ) at hh
        rw [Real.coe_toNNReal _ heps.le] at hh
        linarith
      exact (not_lt_of_ge hux.le) (hsub ⟨hd,hsu⟩)
    refine ⟨hval,?_⟩
    let B := (fun u : NNReal => f (s+u)-f s) '' Icc 0 (t-s)
    have hB : B.Nonempty := ⟨0,0,⟨le_rfl,zero_le⟩,by simp⟩
    have hBbd : BddAbove B := by
      refine ⟨sSup (f '' Icc 0 t)-f s,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact sub_le_sub_right (le_csSup (hb t) ⟨s+u,⟨zero_le,by
        exact (add_le_add_right hu.2 s).trans_eq (add_tsub_cancel_of_le hst)⟩,rfl⟩) _
    have hB0 : 0 ≤ sSup B := le_csSup hBbd ⟨0,⟨le_rfl,zero_le⟩,by simp⟩
    change sSup (f '' Icc 0 t) = f s + sSup B
    apply le_antisymm
    · apply csSup_le (hnonempty t)
      rintro _ ⟨u,hu,rfl⟩
      by_cases hus : u < s
      · have hpre : f u ≤ x := by
          by_contra! hx
          have hh := hfrom u hx
          rw [hs] at hh
          exact (not_lt_of_ge hh) (WithTop.coe_lt_coe.mpr hus)
        linarith
      · have hsu : s ≤ u := le_of_not_gt hus
        have hmem : f u-f s ∈ B := by
          refine ⟨u-s,⟨zero_le,tsub_le_tsub_right hu.2 _⟩,?_⟩
          change f (s+(u-s))-f s = f u-f s
          rw [add_tsub_cancel_of_le hsu]
        linarith [le_csSup hBbd hmem]
    · have h := csSup_le hB (show ∀ z ∈ B, z ≤ sSup (f '' Icc 0 t)-f s from by
          rintro _ ⟨u,hu,rfl⟩
          exact sub_le_sub_right (le_csSup (hb t) ⟨s+u,⟨zero_le,by
            exact (add_le_add_right hu.2 s).trans_eq (add_tsub_cancel_of_le hst)⟩,rfl⟩) _)
      linarith

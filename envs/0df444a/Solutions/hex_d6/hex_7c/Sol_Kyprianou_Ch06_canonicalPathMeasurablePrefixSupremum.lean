-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalPathMeasurablePrefixSupremum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:25:13.198034+00:00
-- url     : https://prove2.me/submissions/b4c71d1c-fddc-4e61-aa52-a03c1a8d2c8a

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A measurable supremum functional on the unrestricted coordinate path space. -/
theorem solution :
    ∃ S : NNReal × (NNReal → ℝ) → ENNReal, Measurable S ∧
      ∀ (f : NNReal → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ t, S (t,f) = ENNReal.ofReal (sSup (f '' Icc 0 t)) := by
  let g (n : ℕ) (q : ℚ) (z : NNReal × (NNReal → ℝ)) :=
    if 0 ≤ (q:ℝ) ∧ (q:ℝ) < (z.1:ℝ) + 1 / (n+1:ℝ)
    then ENNReal.ofReal (z.2 (Real.toNNReal (q:ℝ))) else 0
  let S (z : NNReal × (NNReal → ℝ)) := ⨅ n : ℕ, ⨆ q : ℚ, g n q z
  refine ⟨S,?_,?_⟩
  · apply Measurable.iInf
    intro n
    apply Measurable.iSup
    intro q
    by_cases hq : 0 ≤ (q:ℝ)
    · simp only [g,hq,true_and]
      exact Measurable.ite (measurableSet_lt measurable_const
        ((NNReal.continuous_coe.measurable.comp measurable_fst).add_const _))
        (((measurable_pi_apply _).comp measurable_snd).ennreal_ofReal) measurable_const
    · simp only [g,hq,false_and,if_false]
      exact measurable_const
  intro f hf0 hr hb t
  let M := sSup (f '' Icc 0 t)
  have hM0 : 0 ≤ M := by
    rw [← hf0]
    exact le_csSup (hb t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hnear (u : NNReal) (b c : ℝ) (hub : (u:ℝ) < b) (hc : c < f u) :
      ∃ q : ℚ, 0 ≤ (q:ℝ) ∧ (q:ℝ) < b ∧ c < f (Real.toNNReal (q:ℝ)) := by
    have he : ∀ᶠ v in nhdsWithin u (Ici u), c < f v :=
      (hr u).tendsto (eventually_gt_nhds hc)
    obtain ⟨eps,heps,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    obtain ⟨q,hqu,hqb⟩ := exists_rat_btwn
      (lt_min (show (u:ℝ) < (u:ℝ)+eps by linarith) hub)
    have hq : 0 ≤ (q:ℝ) := u.coe_nonneg.trans hqu.le
    let v := Real.toNNReal (q:ℝ)
    have hv : (v:ℝ) = (q:ℝ) := Real.coe_toNNReal _ hq
    have huv : u ≤ v := NNReal.coe_le_coe.mp (by rw [hv]; exact hqu.le)
    have hd : dist v u < eps := by
      rw [NNReal.dist_eq,hv,abs_of_nonneg (sub_nonneg.mpr hqu.le)]
      linarith [min_le_left ((u:ℝ)+eps) b]
    exact ⟨q,hq,hqb.trans_le (min_le_right _ _),hsub ⟨hd,huv⟩⟩
  change S (t,f) = ENNReal.ofReal M
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro eps heps _
    have hep : 0 < (eps:ℝ) := NNReal.coe_pos.mpr heps
    have he : ∀ᶠ v in nhdsWithin t (Ici t), f v < M+(eps:ℝ) :=
      (hr t).tendsto (eventually_lt_nhds (lt_of_le_of_lt
        (le_csSup (hb t) ⟨t,⟨zero_le,le_rfl⟩,rfl⟩) (by linarith)))
    obtain ⟨delta,hdelta,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hdelta
    refine (iInf_le _ n).trans ?_
    apply iSup_le
    intro q
    dsimp only [g]
    split_ifs with hq
    · let v := Real.toNNReal (q:ℝ)
      have hv : (v:ℝ) = (q:ℝ) := Real.coe_toNNReal _ hq.1
      have hval : f v ≤ M+(eps:ℝ) := by
        by_cases hvt : v ≤ t
        · exact (le_csSup (hb t) ⟨v,⟨zero_le,hvt⟩,rfl⟩).trans (by linarith)
        · have htv : t ≤ v := (lt_of_not_ge hvt).le
          have hd : dist v t < delta := by
            rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htv)),hv]
            linarith [hq.2]
          exact (hsub ⟨hd,htv⟩).le
      calc
        ENNReal.ofReal (f v) ≤ ENNReal.ofReal (M+(eps:ℝ)) := ENNReal.ofReal_le_ofReal hval
        _ = ENNReal.ofReal M + eps := by rw [ENNReal.ofReal_add hM0 eps.coe_nonneg]; simp
    · exact zero_le
  · apply le_iInf
    intro n
    have hM : ∀ c : ℝ, 0 < c → c < M → ENNReal.ofReal c ≤ ⨆ q, g n q (t,f) := by
      intro c hc hcm
      obtain ⟨_,⟨u,hu,rfl⟩,hcu⟩ := (lt_csSup_iff (hb t)
        ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩).mp hcm
      have hub : (u:ℝ) < (t:ℝ)+1/(n+1:ℝ) :=
        lt_of_le_of_lt (NNReal.coe_le_coe.mpr hu.2) (lt_add_of_pos_right _ (by positivity))
      obtain ⟨q,hq0,hqb,hqf⟩ := hnear u _ c hub hcu
      exact (ENNReal.ofReal_le_ofReal hqf.le).trans
        ((show ENNReal.ofReal (f (Real.toNNReal (q:ℝ))) = g n q (t,f) from by dsimp only [g]; rw [if_pos ⟨hq0,hqb⟩]).le.trans
          (le_iSup (fun r : ℚ => g n r (t,f)) q))
    by_contra! hbad
    have hfinit : (⨆ q, g n q (t,f)) ≠ ⊤ := ne_top_of_lt hbad
    have hreal := (ENNReal.lt_ofReal_iff_toReal_lt hfinit).mp hbad
    obtain ⟨c,hc1,hc2⟩ := exists_between hreal
    have hc0 := (ENNReal.toReal_nonneg (a := ⨆ q, g n q (t,f))).trans_lt hc1
    have hh := hM c hc0 hc2
    exact (not_le_of_gt ((ENNReal.lt_ofReal_iff_toReal_lt hfinit).mpr hc1)) hh

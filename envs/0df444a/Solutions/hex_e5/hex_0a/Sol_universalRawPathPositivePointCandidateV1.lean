-- Prove2me | solution 1 for universalRawPathPositivePointCandidateV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:22:36.749605+00:00
-- url     : https://prove2.me/submissions/0829336f-1c8f-45fc-874f-a943df0ef593

import Mathlib
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_57.hex_2a.Thm_positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution :
    ∃ T : ℝ × (NNReal → ℝ) → WithTop NNReal, Measurable T ∧
      (∀ (x : ℝ) (f : NNReal → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t : NNReal, 0 < t → f t = x → T (x,f) ≤ (t : WithTop NNReal)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
        (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
        (X : NNReal → Ω → ℝ)
        (hX : IsLevyProcess X P)
        (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
        (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
        (x : ℝ), ∀ᵐ w ∂P, T (x,fun u => X u w) = Kyprianou.Ch03.firstHittingTime X {x} w := by
  have delayedTranslatedOpenSetHasJointVersionV1
      {Ω : Type} [MeasurableSpace Ω] (X : NNReal → Ω → ℝ)
      (hm : ∀ t, Measurable (X t)) (d : NNReal) (O : Set ℝ) (hO : IsOpen O) :
      ∃ E : ℝ × Ω → WithTop NNReal, Measurable E ∧
        ∀ (x : ℝ) (w : Ω),
          (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) →
          E (x,w) = sInf {u : WithTop NNReal | ∃ t : NNReal,
            d ≤ t ∧ X t w - x ∈ O ∧ u = (t : WithTop NNReal)} := by
    classical
    let Q (q : ℚ) (z : ℝ × Ω) : WithTop NNReal :=
      if d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal z.2 - z.1 ∈ O then
        ((q:ℝ).toNNReal : WithTop NNReal) else ⊤
    have hQ (q : ℚ) : Measurable (Q q) := by
      by_cases hq : d ≤ (q:ℝ).toNNReal
      · simp only [Q,hq,true_and]
        have h : MeasurableSet {z : ℝ × Ω | X (q:ℝ).toNNReal z.2 - z.1 ∈ O} := by
          exact hO.measurableSet.preimage (((hm _).comp measurable_snd).sub measurable_fst)
        exact Measurable.ite h measurable_const measurable_const
      · simp only [Q,hq,false_and,if_false]
        exact measurable_const
    refine ⟨fun z => ⨅ q, Q q z,Measurable.iInf hQ,?_⟩
    intro x w hw
    let T : WithTop NNReal := ⨅ q, Q q (x,w)
    change T = sInf _
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨t,ht,htx,rfl⟩
      by_contra! hbad
      have hB : ∃ b : NNReal, t < b ∧ (b : WithTop NNReal) < T := by
        by_cases he : T = ⊤
        · exact ⟨t+1, by simp, by rw [he]; exact WithTop.coe_lt_top _⟩
        · lift T to NNReal using he with z hz
          obtain ⟨b,htb,hbz⟩ := exists_between (WithTop.coe_lt_coe.mp hbad)
          exact ⟨b,htb,WithTop.coe_lt_coe.mpr hbz⟩
      obtain ⟨b,htb,hbT⟩ := hB
      have hGood : ∀ᶠ u in nhdsWithin t (Ici t), X u w - x ∈ O :=
        ((hw t).sub continuousWithinAt_const).tendsto (hO.mem_nhds htx)
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hGood
      have htbr : (t : ℝ) < (b : ℝ) := by exact_mod_cast htb
      have hmid : (t : ℝ) < min ((t : ℝ) + δ) (b : ℝ) :=
        lt_min (by linarith) htbr
      obtain ⟨q,hqt,hqb⟩ := exists_rat_btwn hmid
      have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hqt
      let u := Real.toNNReal (q : ℝ)
      have hu : (u : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqpos.le
      have hut : t < u := by exact_mod_cast (show (t : ℝ) < (u : ℝ) by rw [hu]; exact hqt)
      have hdist : dist u t < δ := by
        rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
        linarith [min_le_left ((t : ℝ)+δ) (b : ℝ)]
      have hux : X u w - x ∈ O := hBall ⟨hdist,hut.le⟩
      have hub : u < b := by
        exact_mod_cast (show (u : ℝ) < (b : ℝ) by rw [hu]; exact hqb.trans_le (min_le_right _ _))
      have hle : T ≤ (u : WithTop NNReal) := by
        calc
          T ≤ Q q (x,w) := iInf_le _ _
          _ = (u : WithTop NNReal) := by
            change (if d ≤ u ∧ X u w - x ∈ O then (u : WithTop NNReal) else ⊤) = _
            rw [if_pos ⟨ht.trans hut.le,hux⟩]
      exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr hub).trans hbT)
    · apply le_iInf
      intro q
      by_cases hq : d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal w - x ∈ O
      · simp only [Q,hq,if_true]
        apply sInf_le
        exact ⟨_,hq.1,hq.2,rfl⟩
      · simp only [Q,hq,if_false]
        exact le_top

  have translatedThickeningMembershipV1 (K : Set ℝ) (x z d : ℝ) :
      z ∈ Metric.thickening d {y | y - x ∈ K} ↔ z - x ∈ Metric.thickening d K := by
    rw [Metric.mem_thickening_iff, Metric.mem_thickening_iff]
    constructor
    · rintro ⟨y,hy,hd⟩
      exact ⟨y-x,hy,by rwa [Real.dist_eq,show z-x-(y-x)=z-y by ring,← Real.dist_eq]⟩
    · rintro ⟨y,hy,hd⟩
      refine ⟨y+x,?_,?_⟩
      · change y+x-x ∈ K
        simpa using hy
      · rwa [Real.dist_eq,show z-(y+x)=z-x-y by ring,← Real.dist_eq]
  let A := NNReal → ℝ
  let U (t : NNReal) (f : A) := f t
  have hU : ∀ t, Measurable (U t) := fun t => measurable_pi_apply t
  have hJE := fun m n : ℕ => delayedTranslatedOpenSetHasJointVersionV1 U hU
    (1/((m:NNReal)+1)) (Metric.thickening (1/((n:ℝ)+1)) ({0}:Set ℝ)) Metric.isOpen_thickening
  choose E hE hE' using hJE
  let T (xf : ℝ × A) : WithTop NNReal := ⨅ m, ⨆ n, E m n xf
  have hT : Measurable T := Measurable.iInf (fun m => Measurable.iSup (hE m))
  refine ⟨T,hT,?_,?_⟩
  · intro x f hf t ht hfx
    obtain ⟨n,hn⟩ := exists_nat_gt ((t:ℝ)⁻¹)
    have ht' : 0 < (t:ℝ) := ht
    have hDelay : 1 / ((n:NNReal)+1) ≤ t := by
      have hn' : (t:ℝ)⁻¹ < (n:ℝ)+1 := by linarith
      have hle : (((n:ℝ)+1))⁻¹ ≤ (t:ℝ) := (inv_lt_comm₀ (by positivity) ht').mpr hn' |>.le
      exact_mod_cast (by simpa only [one_div] using hle : (1:ℝ)/((n:ℝ)+1) ≤ (t:ℝ))
    unfold T
    refine (iInf_le _ n).trans (iSup_le ?_)
    intro k
    rw [hE' n k x f hf]
    apply sInf_le
    refine ⟨t,hDelay,?_,rfl⟩
    change f t-x ∈ Metric.thickening (1/((k:ℝ)+1)) ({0}:Set ℝ)
    rw [hfx,sub_self,Metric.thickening_singleton]
    exact Metric.mem_ball_self (by positivity)
  · intro Ω inst P instP instQ F X hX hF hFC hr x
    have ha := Kyprianou.Ch03.closedHitDelayedApproxAEEqV1 P F X hX hF {x}
      isClosed_singleton (fun j n => Kyprianou.Ch03.delayedOpenHitStoppingV1 P F X hX hF hFC
        (1 / ((j:NNReal)+1)) _ Metric.isOpen_thickening)
    filter_upwards [hr,ha] with w hw htime
    have heT : T (x,fun u => X u w) = Kyprianou.Ch03.firstHittingTime X {x} w := by
      rw [htime]
      unfold T
      congr with j
      congr with n
      rw [hE' j n x (fun u => X u w) hw]
      congr 1
      apply Set.ext
      intro s
      have he (z : ℝ) : z-x ∈ Metric.thickening (1/((n:ℝ)+1)) ({0}:Set ℝ) ↔
          z ∈ Metric.thickening (1/((n:ℝ)+1)) {x} := by
        rw [← translatedThickeningMembershipV1 _ x z _]
        have he' : {u : ℝ | u-x ∈ ({0}:Set ℝ)} = {x} := by
          apply Set.ext
          intro u
          change u-x = 0 ↔ u = x
          exact sub_eq_zero
        rw [he']
      constructor
      · rintro ⟨t,ht,hz',rfl⟩
        exact ⟨t,⟨ht,(he _).mp hz'⟩,rfl⟩
      · rintro ⟨t,⟨ht,hz'⟩,rfl⟩
        exact ⟨t,ht,(he _).mpr hz',rfl⟩
    exact heT

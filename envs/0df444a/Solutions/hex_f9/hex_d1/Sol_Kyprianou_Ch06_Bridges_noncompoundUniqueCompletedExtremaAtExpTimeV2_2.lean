-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.noncompoundUniqueCompletedExtremaAtExpTimeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:46:55.696122+00:00
-- url     : https://prove2.me/submissions/917adf78-a74e-41ef-a21d-ac797b4dcea8

import Mathlib
import Theorems.hex_cd.hex_37.Thm_Kyprianou_Ch06_Bridges_exponentialClockSeparatedGapAvoidanceV2
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_df.hex_7f.Thm_Kyprianou_Ch06_Bridges_realLevyFixedTimeLeftContinuousV2
import Theorems.hex_21.hex_97.Thm_Kyprianou_Ch06_Bridges_realLevyIndependentClockLeftContinuousV2
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private noncomputable def strictSup (d : ℕ → NNReal) (f : NNReal → ℝ) (t : NNReal) : ℝ :=
  ⨆ n, if d n < t then f (d n) else f 0
private theorem strictSup_measurable (d : ℕ → NNReal) :
    Measurable (fun z : (NNReal → ℝ) × NNReal => strictSup d z.1 z.2) := by
  unfold strictSup
  exact Measurable.iSup fun n => Measurable.ite
    (measurableSet_lt measurable_const measurable_snd)
    ((measurable_pi_apply (d n)).comp measurable_fst)
    ((measurable_pi_apply 0).comp measurable_fst)
private theorem strictSup_eq (d : ℕ → NNReal) (hd : DenseRange d)
    (f : NNReal → ℝ) (t : NNReal) (ht : 0 < t)
    (hb : BddAbove (f '' Icc 0 t))
    (hr : ∀ r, ContinuousWithinAt f (Ici r) r)
    (hl : ContinuousWithinAt f (Iio t) t) :
    strictSup d f t = sSup (f '' Icc 0 t) := by
  let g := fun n : ℕ => if d n < t then f (d n) else f 0
  have hmem (n : ℕ) : g n ∈ f '' Icc 0 t := by
    dsimp [g]
    split
    · exact ⟨d n, ⟨zero_le, le_of_lt ‹d n < t›⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩
  have hg : BddAbove (range g) := hb.mono (range_subset_iff.mpr hmem)
  change (⨆ n, g n) = _
  apply le_antisymm
  · exact ciSup_le fun n => le_csSup hb (hmem n)
  · have hbefore (r : NNReal) (h : r < t) : f r ≤ ⨆ n, g n := by
      obtain ⟨u, _, hu, hlim⟩ := Dense.exists_seq_strictAnti_tendsto_of_lt hd h
      have hwithin : Tendsto u atTop (𝓝[Ici r] r) :=
        tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (hu n).1.1.le⟩
      apply le_of_tendsto ((hr r).tendsto.comp hwithin)
      filter_upwards [] with n
      obtain ⟨k, hk⟩ := (hu n).2
      have hkt : d k < t := hk ▸ (hu n).1.2
      simpa [g, hk, (hu n).1.2] using (le_ciSup hg k)
    apply csSup_le (show (f '' Icc 0 t).Nonempty from ⟨f 0, 0, ⟨le_rfl, ht.le⟩, rfl⟩)
    rintro _ ⟨r, hr', rfl⟩
    rcases lt_or_eq_of_le hr'.2 with h | rfl
    · exact hbefore r h
    · obtain ⟨u, _, hu, hlim⟩ := Dense.exists_seq_strictMono_tendsto_of_lt hd ht
      have hwithin : Tendsto u atTop (𝓝[Iio r] r) :=
        tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (hu n).1.2⟩
      exact le_of_tendsto (hl.tendsto.comp hwithin)
        (Eventually.of_forall fun n => hbefore (u n) (hu n).1.2)

private theorem flexibleSep (f : NNReal → Real) (e : NNReal)
    (d : Nat → NNReal) (b : Nat → Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i : Nat, a < d i ∧ d i < b)
    (hgap : ∀ i : Nat, ∀ s : NNReal, d i < s → ∃ j : Nat, d i < b i j ∧ b i j < s)
    (hb : BddAbove (f '' Icc 0 e))
    (hsep : ∀ i j : Nat, d i < b i j → b i j < e →
      ¬ (sSup (f '' Icc 0 (d i)) = sSup (f '' Icc 0 e) ∧
        sSup (f '' Icc (b i j) e) = sSup (f '' Icc 0 e))) :
    Set.Subsingleton {r : NNReal | r ≤ e ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
        |(u : Real)-(r : Real)| < eps ∧ sSup (f '' Icc 0 e)-eps < f u} := by
  let H := sSup (f '' Icc 0 e)
  let S := {r : NNReal | r ≤ e ∧
    ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
      |(u : Real)-(r : Real)| < eps ∧ H-eps < f u}
  have hbad (r s : NNReal) (hr : r ∈ S) (hs : s ∈ S) (hrs : r < s) : False := by
    obtain ⟨i,hri,his⟩ := hd r s hrs
    obtain ⟨j,hij,hjs⟩ := hgap i s his
    have hje := hjs.le.trans hs.1
    let A := f '' Icc 0 (d i)
    let B := f '' Icc (b i j) e
    have hAs : A ⊆ f '' Icc 0 e := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨hu.1,hu.2.trans (hij.le.trans hje)⟩,rfl⟩
    have hBs : B ⊆ f '' Icc 0 e := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨zero_le,hu.2⟩,rfl⟩
    have hAb : BddAbove A := hb.mono hAs
    have hBb : BddAbove B := hb.mono hBs
    have hAne : A.Nonempty := ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
    have hBne : B.Nonempty := ⟨f (b i j),b i j,⟨le_rfl,hje⟩,rfl⟩
    have hA : sSup A = H := by
      apply le_antisymm
      · exact csSup_le hAne fun x hx => le_csSup hb (hAs hx)
      · by_contra! hlt
        let eps := min (((d i : NNReal) : Real)-(r : Real)) (H-sSup A)
        have heps : 0 < eps := lt_min (sub_pos.mpr (by exact_mod_cast hri))
          (sub_pos.mpr hlt)
        obtain ⟨u,hu,hclose,hval⟩ := hr.2 eps heps
        have hUi : u ≤ d i := by
          apply NNReal.coe_le_coe.mp
          rw [abs_lt] at hclose
          have hh := min_le_left (((d i : NNReal) : Real)-(r : Real)) (H-sSup A)
          change eps ≤ _ at hh
          linarith
        have hval' : f u ≤ sSup A := le_csSup hAb ⟨u,⟨zero_le,hUi⟩,rfl⟩
        have hh := min_le_right (((d i : NNReal) : Real)-(r : Real)) (H-sSup A)
        change eps ≤ _ at hh
        linarith
    have hB : sSup B = H := by
      apply le_antisymm
      · exact csSup_le hBne fun x hx => le_csSup hb (hBs hx)
      · by_contra! hlt
        let eps := min ((s : Real)-((b i j : NNReal) : Real)) (H-sSup B)
        have heps : 0 < eps := lt_min (sub_pos.mpr (by exact_mod_cast hjs))
          (sub_pos.mpr hlt)
        obtain ⟨u,hu,hclose,hval⟩ := hs.2 eps heps
        have hJu : b i j ≤ u := by
          apply NNReal.coe_le_coe.mp
          rw [abs_lt] at hclose
          have hh := min_le_left ((s : Real)-((b i j : NNReal) : Real)) (H-sSup B)
          change eps ≤ _ at hh
          linarith
        have hval' : f u ≤ sSup B := le_csSup hBb ⟨u,⟨hJu,hu⟩,rfl⟩
        have hh := min_le_right ((s : Real)-((b i j : NNReal) : Real)) (H-sSup B)
        change eps ≤ _ at hh
        linarith
    exact hsep i j hij (hjs.trans_le hs.1) ⟨hA,hB⟩
  intro r hr s hs
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact hbad r s hr hs hlt
  · exact hbad s r hs hr hlt

/-- A càdlàg real path is bounded above on every compact interval. -/
private theorem compactBound (f : NNReal → Real)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hl : ∀ t, ∃ l : Real, Tendsto f (𝓝[Iio t] t) (𝓝 l)) (T : NNReal) :
    BddAbove (f '' Icc 0 T) := by
  have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f
    (fun t => (hr t).tendsto) hl T
  convert h using 1
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u.val,u.property,rfl⟩

/-- The suffix maximum equals the initial suffix level plus the maximum of its increments. -/
private theorem shiftSup (f : NNReal → Real) (b e : NNReal) (hbe : b ≤ e)
    (hb : BddAbove (f '' Icc b e)) :
    sSup (f '' Icc b e) = f b +
      sSup ((fun t => f (b+t)-f b) '' Icc 0 (e-b)) := by
  let A := f '' Icc b e
  let B := (fun t => f (b+t)-f b) '' Icc 0 (e-b)
  have hA : A.Nonempty := ⟨f b,b,⟨le_rfl,hbe⟩,rfl⟩
  have hB : B.Nonempty := ⟨0,0,⟨le_rfl,zero_le⟩,by simp⟩
  have hsub : ∀ v ∈ B, v+f b ∈ A := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨b+t,⟨le_self_add,?_⟩,by ring⟩
    calc
      b+t ≤ b+(e-b) := add_le_add_right ht.2 b
      _ = e := add_tsub_cancel_of_le hbe
  have hbb : BddAbove B := by
    refine ⟨sSup A-f b,?_⟩
    intro v hv
    have h := le_csSup hb (hsub v hv)
    linarith
  apply le_antisymm
  · apply csSup_le hA
    rintro _ ⟨t,ht,rfl⟩
    have hm : f t-f b ∈ B := by
      refine ⟨t-b,⟨zero_le,tsub_le_tsub_right ht.2 b⟩,?_⟩
      dsimp
      rw [add_tsub_cancel_of_le ht.1]
    linarith [le_csSup hbb hm]
  · have h := csSup_le hB (fun v hv => show v ≤ sSup A-f b by
      linarith [le_csSup hb (hsub v hv)])
    linarith

/-- Every a.e. property on positive real times has representatives in every positive interval. -/
private theorem goodGap (q : Real → Prop)
    (hq : ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))), q r)
    (u : Real) (hu : 0 < u) :
    ∃ r : Real, 0 < r ∧ r < u ∧ q r := by
  let V := (volume : Measure Real).restrict (Ioo 0 u)
  have hV : V ≠ 0 := (not_congr Measure.restrict_eq_zero).mpr (by
    rw [Real.volume_Ioo,sub_zero]
    exact ENNReal.ofReal_ne_zero_iff.mpr hu)
  letI : NeZero V := ⟨hV⟩
  have hle : V ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono (fun _ h => h.1) le_rfl
  have hh := hq.filter_mono (ae_mono hle)
  obtain ⟨r,hr,hqr⟩ := ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ r ∂V, r ∈ Ioo 0 u).and hh).exists
  exact ⟨r,hr.1,hr.2,hqr⟩

/-- A signed supremum over a separated interval is unique once all gap comparisons avoid equality. -/
private theorem uniqueSign {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (Y : Real → Omega → Real)
    (hY : Measurable (fun z : Real × Omega => Y z.1 z.2))
    (hYX : ∀ r : Real, Y r =ᵐ[P] X r.toNNReal)
    (hAtom : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | Y r w = x} = 0)
    (e : Omega → NNReal) (he : Measurable e) (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} = ENNReal.ofReal (Real.exp (-p*(t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (c : Real) (hc : c*c = 1) :
    ∀ᵐ w ∂P, Set.Subsingleton {r : NNReal | r ≤ e w ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
        |(u : Real)-(r : Real)| < eps ∧
        sSup ((fun t => c*X t w) '' Icc 0 (e w))-eps < c*X u w} := by
  classical
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq NNReal
  have hdense (x y : NNReal) (h : x < y) : ∃ i : Nat, x < d i ∧ d i < y := by
    exact hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr h)
  let H (i : Nat) (f : NNReal → Real) := c*(strictSup d (fun t => c*f t) (d i)-c*f (d i))
  let G (z : (NNReal → Real) × Real) := c*strictSup d (fun t => c*z.1 t) z.2.toNNReal
  have hH (i : Nat) : Measurable (H i) := by
    unfold H
    exact measurable_const.mul (((strictSup_measurable d).comp
      ((measurable_pi_iff.mpr fun t => measurable_const.mul (measurable_pi_apply t)).prodMk
        measurable_const)).sub (measurable_const.mul (measurable_pi_apply _)))
  have hG : Measurable G := by
    unfold G
    have hm : Measurable (fun z : (NNReal → Real) × Real =>
        ((fun t : NNReal => c*z.1 t),z.2.toNNReal)) :=
      by
        apply Measurable.prodMk
        · apply measurable_pi_iff.mpr
          intro t
          exact measurable_const.mul ((measurable_pi_apply t).comp
            (measurable_fst : Measurable (Prod.fst : ((NNReal → Real) × Real) → (NNReal → Real))))
        · exact measurable_snd.real_toNNReal
    exact measurable_const.mul ((strictSup_measurable d).comp hm)
  have hRaw (i : Nat) : Measurable[PerfCorrMSQ.natFiltr X (d i)] (fun w => H i (fun u => X u w)) := by
    have hEval (t : NNReal) (ht : t ≤ d i) : Measurable[PerfCorrMSQ.natFiltr X (d i)] (X t) := by
      apply measurable_iff_comap_le.mpr
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    unfold H strictSup
    apply measurable_const.mul
    apply Measurable.sub _ (measurable_const.mul (hEval _ le_rfl))
    apply Measurable.iSup
    intro j
    by_cases hj : d j < d i
    · simp only [if_pos hj]
      exact measurable_const.mul (hEval _ hj.le)
    · simp only [if_neg hj]
      exact measurable_const.mul (hEval 0 zero_le)
  let Q (i : Nat) (r : Real) :=
    P {w | d i+r.toNNReal ≤ e w ∧
      X (d i+r.toNNReal) w-X (d i) w = H i (fun u => X u w) -
        G ((fun u => X (d i+r.toNNReal+u) w-X (d i+r.toNNReal) w),
          (e w : Real)-((d i+r.toNNReal : NNReal) : Real))} = 0
  have hQ (i : Nat) : ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))), Q i r :=
    Bridges.exponentialClockSeparatedGapAvoidanceV2 P X hX Y hY hYX hAtom
      (d i) (H i) (hH i) (hRaw i) G hG e he p hp hExp hind
  have hselect (i j : Nat) : ∃ r : Real,
      (d i < d j → 0 < r ∧ r < (d j : Real)-(d i : Real) ∧ Q i r) ∧
      (¬ d i < d j → r = 0) := by
    by_cases hij : d i < d j
    · obtain ⟨r,hr,hr',hq⟩ := goodGap (Q i) (hQ i) _ (sub_pos.mpr (by exact_mod_cast hij))
      exact ⟨r,fun _ => ⟨hr,hr',hq⟩,fun h => (h hij).elim⟩
    · exact ⟨0,fun h => (hij h).elim,fun _ => rfl⟩
  choose r hr using hselect
  let b (i j : Nat) := d i+(r i j).toNNReal
  have hgap (i : Nat) (s : NNReal) (hs : d i < s) : ∃ j, d i < b i j ∧ b i j < s := by
    obtain ⟨j,hj,hjs⟩ := hdense _ _ hs
    obtain ⟨hpos,hlt,_⟩ := (hr i j).1 hj
    have hco : ((b i j : NNReal) : Real) = (d i : Real)+r i j := by
      simp [b,Real.coe_toNNReal _ hpos.le]
    refine ⟨j,?_,?_⟩
    · apply NNReal.coe_lt_coe.mp
      rw [hco]
      linarith
    · apply NNReal.coe_lt_coe.mp
      rw [hco]
      have hh : (d j : Real) < (s : Real) := by exact_mod_cast hjs
      linarith
  have havoid (i j : Nat) : ∀ᵐ w ∂P,
      d i < b i j → b i j ≤ e w →
      X (b i j) w-X (d i) w ≠ H i (fun u => X u w) -
        G ((fun u => X (b i j+u) w-X (b i j) w),(e w : Real)-((b i j : NNReal) : Real)) := by
    by_cases hij : d i < d j
    · have h := (hr i j).1 hij
      have hq := h.2.2
      have hh : ∀ᵐ w ∂P, ¬ (b i j ≤ e w ∧
          X (b i j) w-X (d i) w = H i (fun u => X u w) -
          G ((fun u => X (b i j+u) w-X (b i j) w),(e w : Real)-((b i j : NNReal) : Real))) := by
        rw [ae_iff]
        simpa [Q,b] using hq
      exact hh.mono fun w hw _ hbe heq => hw ⟨hbe,heq⟩
    · exact Eventually.of_forall fun w hlt => by
        exfalso
        simpa [b,(hr i j).2 hij] using hlt
  have havoids := ae_all_iff.mpr (fun i : Nat => ae_all_iff.mpr (havoid i))
  have hfix (i : Nat) : ∀ᵐ w ∂P, 0 < d i →
      ContinuousWithinAt (fun t => X t w) (Iio (d i)) (d i) := by
    by_cases h : 0 < d i
    · exact (Bridges.realLevyFixedTimeLeftContinuousV2 P X hX (d i) h).mono (fun _ hw _ => hw)
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  have hfixed := ae_all_iff.mpr hfix
  have hpos : ∀ᵐ w ∂P, 0 < e w := by
    have hm : MeasurableSet {w | 0 < e w} := measurableSet_lt (measurable_const (a := (0 : NNReal))) he
    have hh : P {w | 0 < e w} = 1 := by simpa using hExp 0
    rw [ae_iff]
    change P ({w | 0 < e w}ᶜ) = 0
    rw [measure_compl hm (measure_ne_top _ _),measure_univ,hh,tsub_self]
  have hleft := Bridges.realLevyIndependentClockLeftContinuousV2 P X hX e he hpos hind
  filter_upwards [havoids,hfixed,hleft,hX.2.2.2.2] with w havoidw hfixw hleftw hcad
  let f : NNReal → Real := fun t => c*X t w
  have hright (t : NNReal) : ContinuousWithinAt f (Ici t) t :=
    continuousWithinAt_const.mul (hcad t).1
  have hl (t : NNReal) : ∃ l : Real, Tendsto f (𝓝[Iio t] t) (𝓝 l) := by
    rcases (hcad t).2 with ht | ⟨l,hl⟩
    · subst t
      exact ⟨0,by simp⟩
    · exact ⟨c*l,tendsto_const_nhds.mul hl⟩
  have hb (t : NNReal) := compactBound f hright hl t
  apply flexibleSep f (e w) d b hdense hgap (hb _) 
  intro i j hij hbe heq
  let a := d i
  let v := b i j
  have hA : strictSup d f a = sSup (f '' Icc 0 a) := by
    by_cases ha : a = 0
    · simp [ha,strictSup]
    · exact strictSup_eq d hd f a (pos_iff_ne_zero.mpr ha) (hb _) hright
        (continuousWithinAt_const.mul (hfixw i (pos_iff_ne_zero.mpr ha)))
  let g : NNReal → Real := fun t => f (v+t)-f v
  have hgr (t : NNReal) : ContinuousWithinAt g (Ici t) t := by
    apply ContinuousWithinAt.sub _ continuousWithinAt_const
    exact (hright (v+t)).comp (continuousWithinAt_const.add continuousWithinAt_id)
      (fun x hx => add_le_add_right hx v)
  have hgl : ContinuousWithinAt g (Iio (e w-v)) (e w-v) := by
    apply ContinuousWithinAt.sub _ continuousWithinAt_const
    have hh := (continuousWithinAt_const.mul hleftw : ContinuousWithinAt f (Iio (e w)) (e w))
    rw [← add_tsub_cancel_of_le hbe.le] at hh
    exact hh.comp (continuousWithinAt_const.add continuousWithinAt_id)
      (fun x hx => add_lt_add_right hx v)
  have hsub : BddAbove (f '' Icc v (e w)) := by
    apply (hb (e w)).mono
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨zero_le,ht.2⟩,rfl⟩
  have hgb : BddAbove (g '' Icc 0 (e w-v)) := by
    refine ⟨sSup (f '' Icc v (e w))-f v,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have hmem : f (v+t) ∈ f '' Icc v (e w) := by
      refine ⟨v+t,⟨le_self_add,?_⟩,rfl⟩
      calc
        v+t ≤ v+(e w-v) := add_le_add_right ht.2 v
        _ = e w := add_tsub_cancel_of_le hbe.le
    dsimp [g]
    linarith [le_csSup hsub hmem]
  have hB := strictSup_eq d hd g (e w-v) (tsub_pos_of_lt hbe) hgb hgr hgl
  have hGval : G ((fun u => X (v+u) w-X v w),(e w : Real)-(v : Real)) =
      c*sSup (g '' Icc 0 (e w-v)) := by
    have hT : ((e w : Real)-(v : Real)).toNNReal = e w-v := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast hbe.le)),NNReal.coe_sub hbe.le]
    have hfun : (fun u => c*(X (v+u) w-X v w)) = g := by
      funext u
      dsimp [g,f]
      ring
    dsimp [G]
    rw [hT,hfun,hB]
  have hHval : H i (fun u => X u w) = c*(sSup (f '' Icc 0 a)-f a) := by
    dsimp [H]
    rw [hA]
  have hS := shiftSup f v (e w) hbe.le hsub
  have hEqual : sSup (f '' Icc 0 a) = f v+sSup (g '' Icc 0 (e w-v)) :=
    heq.1.trans (heq.2.symm.trans hS)
  apply havoidw i j hij hbe.le
  change X v w-X a w = H i (fun u => X u w)-G _
  rw [hHval,hGval,hEqual]
  dsimp [f]
  have hcc : c = 1 ∨ c = -1 := by
    have hz : (c-1)*(c+1) = 0 := by nlinarith only [hc]
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hcc with h | h <;> rw [h] <;> ring

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i}) :
    ∀ᵐ w ∂P,
      Set.Subsingleton {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u : Real) - (r : Real)| < eps ∧
          runningMaximum X (e w) w - eps < X u w} ∧
      Set.Subsingleton {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u : Real) - (r : Real)| < eps ∧
          runningMaximum (fun t w => -X t w) (e w) w - eps < -X u w} := by
  classical
  let A : Set Omega := {w | ¬ ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t}
  have hA : P A = 0 := by
    apply (ae_iff).mp
    filter_upwards [hX.2.2.2.2] with w hw t
    exact (hw t).1
  obtain ⟨N,hAN,hNm,hN0⟩ := exists_measurable_superset_of_null hA
  let Z (t : NNReal) (w : Omega) := if w ∈ N then 0 else X t w
  have hZm (t : NNReal) : Measurable (Z t) := Measurable.ite hNm measurable_const (hX.1 t)
  have hZr (w : Omega) (t : NNReal) : ContinuousWithinAt (fun u : NNReal => Z u w) (Ici t) t := by
    by_cases hw : w ∈ N
    · simpa [Z,hw] using (continuousWithinAt_const : ContinuousWithinAt (fun _ : NNReal => (0 : Real)) (Ici t) t)
    · have hr : ∀ u : NNReal, ContinuousWithinAt (fun s : NNReal => X s w) (Ici u) u := by
        by_contra h
        exact hw (hAN h)
      simpa [Z,hw] using hr t
  let Y (r : Real) (w : Omega) := Z r.toNNReal w
  have hY : Measurable (fun q : Real × Omega => Y q.1 q.2) :=
    (AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Z hZm hZr).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hYX (r : Real) : Y r =ᵐ[P] X r.toNNReal := by
    have hn : ∀ᵐ w ∂P, w ∉ N := by rw [ae_iff]; simpa using hN0
    filter_upwards [hn] with w hw
    simp [Y,Z,hw]
  have hAtom (x : Real) : ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))), P {w | Y r w = x} = 0 := by
    filter_upwards [Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P X hX hNonCompound x] with r hr
    have heq : {w | Y r w = x} =ᵐ[P] {w | X r.toNNReal w = x} := by
      filter_upwards [hYX r] with w hw
      change (Y r w = x) = (X r.toNNReal w = x)
      rw [hw]
    rw [measure_congr heq,hr]
  have hplus := uniqueSign P X hX Y hY hYX hAtom e hExpMeas p hp hExp hExpIndependent 1 (by norm_num)
  have hminus := uniqueSign P X hX Y hY hYX hAtom e hExpMeas p hp hExp hExpIndependent (-1) (by norm_num)
  filter_upwards [hplus,hminus] with w hpw hmw
  exact ⟨by simpa [runningMaximum] using hpw,by simpa [runningMaximum] using hmw⟩

-- Prove2me | solution 1 for InventoryExperimentBias.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:55:28.90937+00:00
-- url     : https://prove2.me/submissions/e9267edd-a7a6-42fa-bf3d-2c31acb3e606

import Definitions.hex_07.hex_4b.Def_InventoryExperimentBias_MyopicProblem

open InventoryExperimentBias MeasureTheory Filter Topology

universe u

private lemma total_pos {N T : ℕ} (M : System N T) (n : Fin N) : 0 < M.totalMargin n :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr (M.price_gt_cost n)) (M.holdingCost_nonneg n)

open ProbabilityTheory

private lemma cdf_eq (D : DemandLaw) : D.cdf = (cdf D.P : ℝ → ℝ) := by
  funext x
  rw [cdf_eq_real]
  rfl

private lemma target_below (D : DemandLaw) {q s : ℝ} (hq : 0 < q) (hs : q ≤ D.cdf s) :
    ∃ x ≤ s, x ∈ D.newsvendorTargets q := by
  let A := {x | q ≤ D.cdf x}
  have hA : A.Nonempty := ⟨s, hs⟩
  have hm : Monotone D.cdf := by rw [cdf_eq]; exact (cdf D.P).mono
  have hb : BddBelow A := by
    obtain ⟨y,hy⟩ := ((tendsto_cdf_atBot D.P).eventually (gt_mem_nhds hq)).exists
    rw [← cdf_eq] at hy
    exact ⟨y, fun z hz => le_of_not_gt fun h => (not_lt_of_ge (show q ≤ D.cdf z from hz))
      ((hm h.le).trans_lt hy)⟩
  let a := sInf A
  refine ⟨a, csInf_le hb hs, ?_, ?_⟩
  · have hc : Tendsto D.cdf (𝓝[>] a) (𝓝 (D.cdf a)) := by
      rw [cdf_eq]
      exact ((cdf D.P).right_continuous a).mono Set.Ioi_subset_Ici_self
    apply ge_of_tendsto hc
    filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
    obtain ⟨z,hz,hzx⟩ := exists_lt_of_csInf_lt hA hx
    exact le_trans hz (hm hzx.le)
  · intro y hy
    exact le_of_not_gt fun h => (not_le_of_gt hy) (csInf_le hb h.le)

private lemma zero_level (D : DemandLaw) {I s : ℝ} (hI : 0 ≤ I) (hs : I < s) :
    (∀ y < s, D.cdf y ≤ 0) ↔ s ≤ max I (D.quantile 0) := by
  let A := {x : ℝ | 0 < D.cdf x}
  obtain ⟨z,hz⟩ := ((tendsto_cdf_atTop D.P).eventually (lt_mem_nhds zero_lt_one)).exists
  rw [← cdf_eq] at hz
  have hn : A.Nonempty := ⟨z,hz⟩
  simp only [DemandLaw.quantile, if_true, le_max_iff, not_le.mpr hs, false_or]
  constructor
  · exact fun h => le_csInf hn fun y hy => le_of_not_gt fun hys => (not_lt.mpr (h y hys)) hy
  · intro h y hy
    by_cases hb : BddBelow A
    · exact le_of_not_gt fun hy' => (not_le_of_gt hy) (h.trans (csInf_le hb hy'))
    · change s ≤ sInf A at h
      rw [Real.sInf_of_not_bddBelow hb] at h
      linarith

section
variable {N T : ℕ} (M : System N T) (D : Fin N → DemandLaw)

private noncomputable def gain (n : Fin N) (s : ℝ) :=
  ∫ d, M.positiveReward n s d ∂(D n).P

private noncomputable def marginal (n : Fin N) (s : ℝ) :=
  M.margin n - M.totalMargin n * (D n).cdf s

private lemma marginal_anti (n : Fin N) : Antitone (marginal M D n) := by
  intro x y h
  unfold marginal
  rw [cdf_eq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left ((cdf _).mono h) (total_pos M n).le) _

private lemma marginal_right (n : Fin N) (s : ℝ) :
    Tendsto (marginal M D n) (𝓝[>] s) (𝓝 (marginal M D n s)) := by
  unfold marginal
  rw [cdf_eq]
  have hc : ContinuousWithinAt (cdf (D n).P) (Set.Ioi s) s :=
    ((cdf _).right_continuous _).mono Set.Ioi_subset_Ici_self
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hc)

private lemma supporting (n : Fin N) (s x : ℝ) :
    gain M D n x ≤ gain M D n s + marginal M D n s * (x - s) := by
  let f (t d : ℝ) := max (t - d) 0
  have hf (t : ℝ) : Integrable (f t) (D n).P :=
    ((integrable_const t).sub (D n).integrable_id).sup (integrable_const 0)
  have eg (t : ℝ) : gain M D n t = M.margin n * t - M.totalMargin n * ∫ d, f t d ∂(D n).P := by
    change (∫ d, M.margin n * t - M.totalMargin n * f t d ∂(D n).P) = _
    rw [integral_sub (integrable_const _) ((hf t).const_mul _), integral_const_mul (M.totalMargin n)]
    simp
  have hi : (D n).cdf s * (x - s) ≤ (∫ d, f x d ∂(D n).P) - ∫ d, f s d ∂(D n).P := by
    rw [← integral_sub (hf x) (hf s)]
    change (D n).P.real (Set.Iic s) • (x-s) ≤ _
    rw [← integral_indicator_const _ measurableSet_Iic]
    apply integral_mono ((integrable_const _).indicator measurableSet_Iic) ((hf x).sub (hf s))
    intro d
    change (Set.Iic s).indicator (fun _ => x-s) d ≤ f x d - f s d
    by_cases h : d ≤ s
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr h)]
      dsimp [f]
      rw [max_eq_left (sub_nonneg.mpr h)]
      linarith only [le_max_left (x-d) (0:ℝ)]
    · rw [Set.indicator_of_notMem (show d ∉ Set.Iic s from h)]
      dsimp [f]
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
      exact sub_nonneg.mpr (le_max_right _ _)
  rw [eg, eg, marginal]
  linarith only [mul_le_mul_of_nonneg_left hi (total_pos M n).le]

private lemma gain_cont (n : Fin N) : Continuous (gain M D n) := by
  have hc : ConcaveOn ℝ Set.univ (gain M D n) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    let s := a*x + b*y
    have h := mul_le_mul_of_nonneg_left (supporting M D n s x) ha
    have k := mul_le_mul_of_nonneg_left (supporting M D n s y) hb
    have hsum : a * (x - s) + b * (y - s) = 0 := by
      calc
        _ = s - (a+b)*s := by dsimp [s]; ring
        _ = 0 := by rw [hab]; ring
    change _ ≤ gain M D n s
    linarith only [h, k, congrArg (fun r => r * gain M D n s) hab,
      congrArg (fun r => marginal M D n s * r) hsum]
  exact continuousOn_univ.mp (hc.continuousOn isOpen_univ)

private def supports (I : Fin N → ℝ) (l : ℝ) (n : Fin N) (s : ℝ) : Prop :=
  I n ≤ s ∧ marginal M D n s ≤ l ∧ (I n < s → ∀ y < s, l ≤ marginal M D n y)

private lemma opt_iff (I : Fin N → ℝ) (l : ℝ) (n : Fin N) (s : ℝ) :
    (I n ≤ s ∧ ∀ x, I n ≤ x → itemLagrangian M D l n x ≤ itemLagrangian M D l n s) ↔
      supports M D I l n s := by
  change (I n ≤ s ∧ ∀ x, I n ≤ x → gain M D n x - l * x ≤ gain M D n s - l * s) ↔ _
  constructor
  · rintro ⟨hs,ho⟩
    refine ⟨hs, le_of_tendsto (marginal_right M D n s) ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x (hx : s < x)
      by_contra! h
      linarith only [ho x (hs.trans hx.le), supporting M D n x s,
        mul_lt_mul_of_pos_right h (sub_pos.mpr hx)]
    · intro hs' y hy
      let z := max (I n) y
      have hz : z < s := max_lt hs' hy
      apply le_trans _ (marginal_anti M D n (show y ≤ z from le_max_right _ _))
      by_contra! h
      linarith only [ho z (le_max_left _ _), supporting M D n z s,
        mul_lt_mul_of_pos_right h (sub_pos.mpr hz)]
  · rintro ⟨hs,hr,hl⟩
    refine ⟨hs, ?_⟩
    intro x hx
    rcases le_or_gt s x with h|h
    · linarith only [supporting M D n s x, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)]
    · have hc : Tendsto (fun z => gain M D n z - l*z) (𝓝[<] s) (𝓝 (gain M D n s - l*s)) :=
        ((gain_cont M D n).continuousAt.sub (continuousAt_const.mul continuousAt_id)).mono_left
          nhdsWithin_le_nhds
      apply ge_of_tendsto hc
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
        with z (hz : z < s) (hxz : x < z)
      linarith only [supporting M D n z x, mul_le_mul_of_nonneg_right (hl (hx.trans_lt h) z hz)
        (sub_nonneg.mpr hxz.le)]

private lemma law_iff (I : Fin N → ℝ) (hI : ∀ i, 0 ≤ I i) (l : ℝ) (n : Fin N) (s : ℝ) :
    s ∈ lawMaximizers M I D l n ↔ supports M D I l n s := by
  have hp := total_pos M n
  have hm : Monotone (D n).cdf := by rw [cdf_eq]; exact (cdf _).mono
  have hz (x : ℝ) : 0 ≤ (D n).cdf x := ENNReal.toReal_nonneg
  unfold lawMaximizers supports marginal
  split_ifs with h e
  · let q := (M.margin n - l) / M.totalMargin n
    have hq : 0 < q := div_pos (sub_pos.mpr h) hp
    have right (x : ℝ) : q ≤ (D n).cdf x ↔
        M.margin n - M.totalMargin n * (D n).cdf x ≤ l := by
      rw [div_le_iff₀ hp]
      constructor <;> intro <;> linarith
    have left (x : ℝ) : (D n).cdf x ≤ q ↔
        l ≤ M.margin n - M.totalMargin n * (D n).cdf x := by
      rw [le_div_iff₀ hp]
      constructor <;> intro <;> linarith
    constructor
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      refine ⟨le_max_left _ _, (right _).mp (le_trans hx (hm (le_max_right _ _))), ?_⟩
      intro hs y hys
      apply (left _).mp
      apply hy
      have hix := (lt_max_iff.mp hs).resolve_left (lt_irrefl _)
      simpa only [max_eq_right hix.le] using hys
    · rintro ⟨hs,hr,hl⟩
      rcases hs.eq_or_lt with hs|hs
      · obtain ⟨x,hx,ht⟩ := target_below (D n) hq ((right _).mpr hr)
        exact ⟨x,ht, by simpa only [hs] using max_eq_left hx⟩
      · exact ⟨s,⟨(right _).mpr hr, fun y hy => (left _).mpr (hl hs y hy)⟩, max_eq_right hs.le⟩
  · subst l
    have hr : M.margin n - M.totalMargin n * (D n).cdf s ≤ M.margin n :=
      sub_le_self _ (mul_nonneg hp.le (hz s))
    simp only [Set.mem_Icc, hr, true_and]
    refine and_congr_right fun hs => ?_
    rcases hs.eq_or_lt with he|he
    · simp [← he, le_max_left]
    · rw [← zero_level (D n) (hI n) he]
      simp only [he, true_implies]
      refine forall_congr' fun y => imp_congr_right fun _ => ?_
      constructor
      · intro h'
        linarith only [mul_nonpos_of_nonneg_of_nonpos hp.le h']
      · intro h'
        by_contra! hh
        linarith only [h', mul_pos hp hh]
  · have hlt := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm e)
    have hr (x : ℝ) : M.margin n - M.totalMargin n * (D n).cdf x < l :=
      (sub_le_self _ (mul_nonneg hp.le (hz x))).trans_lt hlt
    constructor
    · rintro (rfl : s = I n)
      exact ⟨le_rfl, (hr _).le, fun h' => False.elim (lt_irrefl _ h')⟩
    · rintro ⟨hs,_,hl⟩
      exact hs.eq_or_lt.elim Eq.symm fun h' => False.elim ((hr _).not_ge (hl h' _ h'))

private lemma sum_update (f : Fin N → ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) (z : ℝ) :
    (∑ n, f n (Function.update x i z n)) = (∑ n, f n (x n)) - f i (x i) + f i z := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (fun n => f n (x n)) (Finset.mem_univ i)]
  rw [Function.update_self, add_sub_cancel_right]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma update_lower (I x : Fin N → ℝ) (hx : ∀ n, I n ≤ x n) (i : Fin N) (z : ℝ)
    (hz : I i ≤ z) : ∀ n, I n ≤ Function.update x i z n := by
  intro n
  by_cases h : n = i
  · subst n; simpa using hz
  · rw [Function.update_of_ne h]; exact hx n

private lemma maximum_exists (I : Fin N → ℝ) (hI0 : ∀ i, 0 ≤ I i)
    (hI : (∑ n, I n) ≤ M.capacity) : ∃ S, (myopicFromLaws M I D).IsOptimal S := by
  let K := {S : Fin N → ℝ | (∀ i, I i ≤ S i) ∧ (∑ i, S i) ≤ M.capacity}
  have hk : IsCompact K := by
    refine (isCompact_Icc (a := I) (b := fun _ => M.capacity)).of_isClosed_subset ?_ ?_
    · have cont : Continuous (fun x : Fin N → ℝ => ∑ i, x i) := by fun_prop
      exact (isClosed_Ici (a := I)).inter (isClosed_le cont (continuous_const (y := M.capacity)))
    · intro x hx
      refine ⟨hx.1, fun n => ?_⟩
      exact (Finset.single_le_sum (fun i _ => (hI0 i).trans (hx.1 i)) (Finset.mem_univ n)).trans hx.2
  have hc : Continuous (fun S : Fin N → ℝ => ∑ n, gain M D n (S n)) :=
    continuous_finsetSum _ fun i _ => (gain_cont M D i).comp (continuous_apply i)
  obtain ⟨S,hS,ho⟩ := hk.exists_isMaxOn ⟨I,fun _ => le_rfl,hI⟩ hc.continuousOn
  exact ⟨S,hS,fun x hx => ho hx⟩

private lemma price_exists (hN : 0 < N) (I S : Fin N → ℝ)
    (ho : (myopicFromLaws M I D).IsOptimal S) :
    ∃ l : ℝ, 0 ≤ l ∧ (∀ i, supports M D I l i (S i)) ∧ l * (M.capacity - ∑ i, S i) = 0 := by
  have hlo : ∀ n, I n ≤ S n := ho.1.1
  have hc := ho.1.2
  have opt : ∀ x : Fin N → ℝ, (∀ i, I i ≤ x i) → (∑ i, x i) ≤ M.capacity →
      (∑ i, gain M D i (x i)) ≤ ∑ i, gain M D i (S i) := fun x hx hb => ho.2 x ⟨hx,hb⟩
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => marginal M D i (S i))
    Finset.univ_nonempty
  let l := max 0 (marginal M D j (S j))
  refine ⟨l, le_max_left _ _, fun i => ⟨hlo i, (hj i (Finset.mem_univ i)).trans
    (le_max_right _ _), ?_⟩, ?_⟩
  · intro hi y hy
    let a := max (I i) y
    have ha : a < S i := max_lt hi hy
    have hl : I i ≤ a := le_max_left _ _
    have hya : y ≤ a := le_max_right _ _
    apply max_le
    · have hcap : (∑ n, Function.update S i a n) ≤ M.capacity := by
        rw [sum_update (fun _ x => x)]
        linarith only [hc, ha]
      have h := opt _ (update_lower I S hlo i a hl) hcap
      rw [sum_update] at h
      apply le_trans _ (marginal_anti M D i hya)
      by_contra! hn
      linarith only [h, supporting M D i a (S i), mul_neg_of_neg_of_pos hn (sub_pos.mpr ha)]
    · by_cases he : j = i
      · subst j; exact marginal_anti M D i hy.le
      by_contra! h
      have ev := (marginal_right M D j (S j)).eventually (lt_mem_nhds h)
      have hx0 : ∀ᶠ x in 𝓝[>] (S j), S j < x := self_mem_nhdsWithin
      have hx1 : ∀ᶠ x in 𝓝[>] (S j), x < S j + (S i - a) :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith only [ha]))
      obtain ⟨x, hx, hxx, hmx⟩ := (hx0.and (hx1.and ev)).exists
      let b := S i - (x - S j)
      have hb : a ≤ b := by dsimp [b]; linarith only [hxx]
      let U := Function.update S i b
      have hu : U j = S j := Function.update_of_ne he _ _
      have hcap : (∑ n, Function.update U j x n) ≤ M.capacity := by
        rw [sum_update (fun _ x => x), hu]
        unfold U
        rw [sum_update (fun _ x => x)]
        dsimp [b]
        linarith only [hc]
      have hk := opt _ (update_lower I U (update_lower I S hlo i b (hl.trans hb)) j x
        ((hlo j).trans hx.le)) hcap
      rw [sum_update, hu] at hk
      unfold U at hk
      rw [sum_update] at hk
      have hm := (marginal_anti M D i (hya.trans hb)).trans_lt hmx
      have k := mul_lt_mul_of_pos_right hm (sub_pos.mpr hx)
      have eq : S i - b = x - S j := by dsimp [b]; ring
      have hsup := supporting M D i b (S i)
      rw [eq] at hsup
      linarith only [hk, supporting M D j x (S j), hsup, k]
  · rcases hc.eq_or_lt with he|he
    · rw [he]; ring
    · suffices marginal M D j (S j) ≤ 0 by rw [show l = 0 from max_eq_left this, zero_mul]
      apply le_of_tendsto (marginal_right M D j (S j))
      have h : S j < S j + (M.capacity - ∑ n, S n) := by linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
        with x (hx : S j < x) (hx' : x < S j + (M.capacity - ∑ n, S n))
      have hcap : (∑ n, Function.update S j x n) ≤ M.capacity := by
        rw [sum_update (fun _ x => x)]
        linarith only [hx']
      have hk := opt _ (update_lower I S hlo j x ((hlo j).trans hx.le)) hcap
      rw [sum_update] at hk
      by_contra! hn
      linarith only [hk, supporting M D j x (S j), mul_pos hn (sub_pos.mpr hx)]

end

theorem solution {N T : ℕ} (hN : 0 < N) (M : System N T)
    (I : Fin N → ℝ) (hI0 : ∀ n, 0 ≤ I n) (hI : (∑ n, I n) ≤ M.capacity) (D : Fin N → DemandLaw) :
    (∀ lambda, 0 ≤ lambda → ∀ n,
      {s : ℝ | I n ≤ s ∧ ∀ s', I n ≤ s' →
        itemLagrangian M D lambda n s' ≤ itemLagrangian M D lambda n s} =
        lawMaximizers M I D lambda n) ∧
    ∃ lambda : ℝ, ∃ S : Fin N → ℝ,
      0 ≤ lambda ∧ (∀ n, S n ∈ lawMaximizers M I D lambda n) ∧
      (∑ n, S n) ≤ M.capacity ∧
      lambda * (M.capacity - ∑ n, S n) = 0 ∧
      (myopicFromLaws M I D).IsOptimal S := by
  constructor
  · intro l _ n
    ext s
    exact (opt_iff M D I l n s).trans (law_iff M D I hI0 l n s).symm
  · obtain ⟨S,ho⟩ := maximum_exists M D I hI0 hI
    obtain ⟨l,hl,hs,hc⟩ := price_exists M D hN I S ho
    exact ⟨l,S,hl,fun n => (law_iff M D I hI0 l n _).mpr (hs n),ho.1.2,hc,ho⟩

-- Prove2me | solution 1 for CondConvexRisk.Representation.FS.l2_sep_ball
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:53.899002+00:00
-- url     : https://prove2.me/submissions/11864881-b89a-4f53-bb25-b2381d64ed91

import Mathlib

open MeasureTheory Filter Topology Set
open scoped Pointwise

namespace CondConvexRisk.Representation.FS.AuxL2Sep

/-- Forward convex combinations of a bounded sequence in a real inner product space can be
chosen to form a Cauchy sequence. -/
theorem fcc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (M : ℝ) (hM : ∀ k, ‖x k‖ ≤ M) :
    ∃ y : ℕ → E, (∀ k, y k ∈ convexHull ℝ (x '' Ici k)) ∧ CauchySeq y := by
  set H : ℕ → Set E := fun k => convexHull ℝ (x '' Ici k) with hHdef
  have hHanti : ∀ k j, k ≤ j → H j ⊆ H k := by
    intro k j hkj
    apply convexHull_mono
    exact image_mono (Ici_subset_Ici.2 hkj)
  have hxH : ∀ k, x k ∈ H k := fun k => subset_convexHull ℝ _ ⟨k, le_refl k, rfl⟩
  set a : ℕ → ℝ := fun k => sInf (norm '' H k) with hadef
  have hbdd : ∀ k, BddBelow (norm '' H k) := fun k => ⟨0, by
    rintro _ ⟨y, -, rfl⟩; exact norm_nonneg _⟩
  have hne : ∀ k, (norm '' H k).Nonempty := fun k => ⟨_, ⟨x k, hxH k, rfl⟩⟩
  have ha_le : ∀ k, ∀ y ∈ H k, a k ≤ ‖y‖ := fun k y hy =>
    csInf_le (hbdd k) ⟨y, hy, rfl⟩
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k =>
    le_csInf (hne k) (by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg _)
  have ha_M : ∀ k, a k ≤ M := fun k => (ha_le k _ (hxH k)).trans (hM k)
  have ha_mono : Monotone a := by
    intro k j hkj
    apply le_csInf (hne j)
    rintro _ ⟨y, hy, rfl⟩
    exact ha_le k y (hHanti k j hkj hy)
  have hy : ∀ k, ∃ y ∈ H k, ‖y‖ < a k + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : a k < a k + 1 / ((k : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨y, hyH, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hne k) hlt
    exact ⟨y, hyH, hy⟩
  choose y hyH hylt using hy
  refine ⟨y, hyH, ?_⟩
  set A : ℝ := ⨆ k, a k with hAdef
  have hbddA : BddAbove (range a) := ⟨M, by rintro _ ⟨k, rfl⟩; exact ha_M k⟩
  have haA : ∀ k, a k ≤ A := fun k => le_ciSup hbddA k
  have htA : Tendsto a atTop (𝓝 A) := tendsto_atTop_ciSup ha_mono hbddA
  have he : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- key estimate
  have key : ∀ k j l, k ≤ j → k ≤ l →
      ‖y j - y l‖ ^ 2 ≤ 4 * (A + 1 / ((k : ℝ) + 1)) ^ 2 - 4 * a k ^ 2 := by
    intro k j l hkj hkl
    have hjk : y j ∈ H k := hHanti k j hkj (hyH j)
    have hlk : y l ∈ H k := hHanti k l hkl (hyH l)
    have hmid : (1 / 2 : ℝ) • y j + (1 / 2 : ℝ) • y l ∈ H k :=
      (convex_convexHull ℝ _) hjk hlk (by norm_num) (by norm_num) (by norm_num)
    have h1 := ha_le k _ hmid
    have hmid' : (1 / 2 : ℝ) • y j + (1 / 2 : ℝ) • y l = (1 / 2 : ℝ) • (y j + y l) := by
      rw [smul_add]
    rw [hmid', norm_smul] at h1
    have h1' : 2 * a k ≤ ‖y j + y l‖ := by
      have : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      rw [this] at h1; linarith
    have hpar := parallelogram_law_with_norm ℝ (y j) (y l)
    have ej : 1 / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k : ℝ) ≤ j := by exact_mod_cast hkj
      linarith
    have el : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      linarith
    have nj : ‖y j‖ ≤ A + 1 / ((k : ℝ) + 1) := by
      have := hylt j; have := haA j; linarith
    have nl : ‖y l‖ ≤ A + 1 / ((k : ℝ) + 1) := by
      have := hylt l; have := haA l; linarith
    have hak := ha_nonneg k
    have hn1 := norm_nonneg (y j)
    have hn2 := norm_nonneg (y l)
    have hsq1 : ‖y j‖ ^ 2 ≤ (A + 1 / ((k : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hn1 nj 2
    have hsq2 : ‖y l‖ ^ 2 ≤ (A + 1 / ((k : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hn2 nl 2
    have hsq3 : (2 * a k) ^ 2 ≤ ‖y j + y l‖ ^ 2 := pow_le_pow_left₀ (by linarith) h1' 2
    nlinarith
  have hlim : Tendsto (fun k : ℕ => 4 * (A + 1 / ((k : ℝ) + 1)) ^ 2 - 4 * a k ^ 2) atTop
      (𝓝 (4 * (A + 0) ^ 2 - 4 * A ^ 2)) :=
    ((tendsto_const_nhds.add he).pow 2 |>.const_mul 4).sub ((htA.pow 2).const_mul 4)
  have hlim' : Tendsto (fun k : ℕ => 4 * (A + 1 / ((k : ℝ) + 1)) ^ 2 - 4 * a k ^ 2) atTop
      (𝓝 0) := by
    convert hlim using 2; ring
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨N, hN⟩ := (tendsto_order.1 hlim').2 _ hε2 |>.exists_forall_of_atTop
  refine ⟨N, fun j hj l hl => ?_⟩
  have h := key N j l hj hl
  have h2 := hN N le_rfl
  rw [dist_eq_norm]
  have : ‖y j - y l‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt h h2
  exact lt_of_pow_lt_pow_left₀ 2 hε.le this


theorem ballB_convex {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ) :
    Convex ℝ {g : Lp ℝ 2 P | ∀ᵐ ω ∂P, |g ω| ≤ r} := by
  intro g hg h hh a b ha hb hab
  simp only [mem_ofPred_eq] at *
  filter_upwards [hg, hh, Lp.coeFn_add (a • g) (b • h), Lp.coeFn_smul a g, Lp.coeFn_smul b h]
    with ω h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc |a * g ω + b * h ω| ≤ |a * g ω| + |b * h ω| := abs_add_le _ _
    _ = a * |g ω| + b * |h ω| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

theorem ballB_closed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ) :
    IsClosed {g : Lp ℝ 2 P | ∀ᵐ ω ∂P, |g ω| ≤ r} := by
  apply IsSeqClosed.isClosed
  intro u g hu hlim
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ ω ∂P, ∀ n, |u n ω| ≤ r := ae_all_iff.2 hu
  simp only [mem_ofPred_eq]
  filter_upwards [hae, hall] with ω h1 h2
  exact le_of_tendsto' ((continuous_abs.tendsto _).comp h1) (fun i => h2 _)

end CondConvexRisk.Representation.FS.AuxL2Sep

open CondConvexRisk.Representation.FS.AuxL2Sep

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Set (Lp ℝ 2 P)) (hQc : Convex ℝ Q) (hQcl : IsClosed Q) (R r : ℝ)
    (hR : ∀ q ∈ Q, ∀ᵐ ω ∂P, |q ω| ≤ R) (hr : 0 ≤ r)
    (hdisj : ∀ q ∈ Q, ¬ ∀ᵐ ω ∂P, |q ω| ≤ r) :
    ∃ z : Lp ℝ 2 P, (∀ q ∈ Q, 2 ≤ inner ℝ z q) ∧ r * ∫ ω, |z ω| ∂P ≤ 2 := by
  rcases Q.eq_empty_or_nonempty with hQe | ⟨q0, hq0⟩
  · refine ⟨0, by simp [hQe], ?_⟩
    have : ∫ ω, |(0 : Lp ℝ 2 P) ω| ∂P = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω h
        rw [h]; simp
    rw [this, mul_zero]; norm_num
  set B : Set (Lp ℝ 2 P) := {g : Lp ℝ 2 P | ∀ᵐ ω ∂P, |g ω| ≤ r} with hBdef
  have hBc : Convex ℝ B := ballB_convex P r
  have hBcl : IsClosed B := ballB_closed P r
  have h0B : (0 : Lp ℝ 2 P) ∈ B := by
    simp only [hBdef, mem_ofPred_eq]
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω h
    rw [h]; simpa using hr
  -- the gap
  have hgap : ∃ δ > 0, ∀ q ∈ Q, ∀ b ∈ B, δ ≤ ‖q - b‖ := by
    by_contra hcon
    push Not at hcon
    have hk : ∀ k : ℕ, ∃ q ∈ Q, ∃ b ∈ B, ‖q - b‖ < 1 / ((k : ℝ) + 1) :=
      fun k => hcon _ (by positivity)
    choose q hq b hb hqb using hk
    obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, ∀ k, ‖b k‖ ≤ Cb :=
      ⟨_, fun k => Lp.norm_le_of_ae_bound hr (by
        filter_upwards [hb k] with ω h
        simpa [Real.norm_eq_abs] using h)⟩
    have hM : ∀ k, ‖q k‖ ≤ Cb + 1 := by
      intro k
      have h1 := norm_le_norm_add_norm_sub' (q k) (b k)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith [hCb k, hqb k]
    obtain ⟨y, hyH, hyC⟩ := fcc q (Cb + 1) hM
    obtain ⟨yl, hyl⟩ := cauchySeq_tendsto_of_complete hyC
    have hyQ : ∀ k, y k ∈ Q := fun k =>
      convexHull_min (image_subset_iff.2 fun j _ => hq j) hQc (hyH k)
    have hylQ : yl ∈ Q := hQcl.mem_of_tendsto hyl (Eventually.of_forall hyQ)
    have hyB : ∀ k : ℕ, y k ∈ B + Metric.closedBall (0 : Lp ℝ 2 P) (1 / ((k : ℝ) + 1)) := by
      intro k
      refine convexHull_min ?_ (hBc.add (convex_closedBall _ _)) (hyH k)
      rintro _ ⟨j, hj, rfl⟩
      refine ⟨b j, hb j, q j - b j, ?_, add_sub_cancel _ _⟩
      rw [mem_closedBall_zero_iff]
      refine (hqb j).le.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      have : (k : ℝ) ≤ j := by exact_mod_cast (show k ≤ j from hj)
      linarith
    choose bb hbb e he hsum using fun k => Set.mem_add.1 (hyB k)
    have he0 : Tendsto e atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => mem_closedBall_zero_iff.1 (he k))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hbbeq : bb = fun k => y k - e k := funext fun k => by rw [← hsum k]; abel
    have hbbl : Tendsto bb atTop (𝓝 yl) := by
      rw [hbbeq]; simpa using hyl.sub he0
    have hylB : yl ∈ B := hBcl.mem_of_tendsto hbbl (Eventually.of_forall hbb)
    exact hdisj yl hylQ hylB
  obtain ⟨δ, hδ, hgap⟩ := hgap
  set K : Set (Lp ℝ 2 P) := closure (Q - B) with hKdef
  have hKc : Convex ℝ K := (hQc.sub hBc).closure
  have hKne : K.Nonempty := ⟨q0 - 0, subset_closure (Set.sub_mem_sub hq0 h0B)⟩
  have hKcomp : IsComplete K := isClosed_closure.isComplete
  have hKnorm : ∀ w ∈ K, δ ≤ ‖w‖ := by
    intro w hw
    have : Q - B ⊆ {w : Lp ℝ 2 P | δ ≤ ‖w‖} := by
      rintro _ ⟨q, hq, b, hb, rfl⟩
      exact hgap q hq b hb
    exact closure_minimal this (isClosed_le continuous_const continuous_norm) hw
  obtain ⟨v, hvK, hv⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKcomp hKc 0
  have hin := (norm_eq_iInf_iff_real_inner_le_zero hKc hvK).1 hv
  have hvw : ∀ w ∈ K, ‖v‖ ^ 2 ≤ inner ℝ v w := by
    intro w hw
    have := hin w hw
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at this
    linarith
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hδ (hKnorm v hvK)
  -- the test function r * sign v
  have hvm : Measurable (fun ω => v ω) := (Lp.stronglyMeasurable v).measurable
  set g0 : Ω → ℝ := fun ω => if 0 ≤ v ω then r else -r with hg0def
  have hg0m : Measurable g0 :=
    Measurable.ite (measurableSet_le measurable_const hvm) measurable_const measurable_const
  have hg0mem : MemLp g0 2 P := by
    refine MemLp.of_bound hg0m.aestronglyMeasurable r (Eventually.of_forall fun ω => ?_)
    simp only [hg0def, Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_nonneg hr]
  set b0 : Lp ℝ 2 P := hg0mem.toLp g0 with hb0def
  have hb0B : b0 ∈ B := by
    simp only [hBdef, mem_ofPred_eq]
    filter_upwards [MemLp.coeFn_toLp hg0mem] with ω h
    rw [h]; simp only [hg0def]
    split_ifs <;> simp [abs_of_nonneg hr]
  have hvb0 : inner ℝ v b0 = r * ∫ ω, |v ω| ∂P := by
    rw [L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hg0mem] with ω h
    rw [h]
    simp only [hg0def]
    split_ifs with h0
    · simp [abs_of_nonneg h0]
    · push Not at h0
      simp [abs_of_neg h0]
  set I1 : ℝ := ∫ ω, |v ω| ∂P with hI1
  have hI1nn : 0 ≤ I1 := integral_nonneg fun _ => abs_nonneg _
  set s : ℝ := ‖v‖ ^ 2 + r * I1 with hsdef
  have hs : 0 < s := by
    have : 0 ≤ r * I1 := mul_nonneg hr hI1nn
    positivity
  have hvq : ∀ q ∈ Q, s ≤ inner ℝ v q := by
    intro q hq
    have h1 := hvw (q - b0) (subset_closure (Set.sub_mem_sub hq hb0B))
    rw [inner_sub_right, hvb0] at h1
    simp only [hsdef]; linarith
  refine ⟨(2 / s) • v, fun q hq => ?_, ?_⟩
  · rw [real_inner_smul_left]
    have := hvq q hq
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    nlinarith
  · have hint : ∫ ω, |((2 / s) • v) ω| ∂P = 2 / s * I1 := by
      rw [hI1, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul (2 / s) v] with ω h
      rw [h, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    rw [hint]
    have : r * I1 ≤ s := by simp only [hsdef]; nlinarith [sq_nonneg ‖v‖]
    rw [show r * (2 / s * I1) = 2 * (r * I1) / s by ring, div_le_iff₀ hs]
    linarith

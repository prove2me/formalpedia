-- Prove2me | solution 3 for PowerOfDUniversality.Fluid.theorem_2_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:14:55.002457+00:00
-- url     : https://prove2.me/submissions/2acc8bbd-56c0-4a93-b8d0-ad6aa0c0eac6

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model
import Definitions.hex_93.hex_bb.Def_PowerOfDUniversality_Fluid_FluidSpace

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Fluid.DisAux

open PowerOfDUniversality.Fluid

/-- All `N` servers busy with one task. -/
noncomputable def Qfull (N : ℕ) : ℕ →₀ ℕ := Finsupp.single 0 N + Finsupp.single 1 N

lemma Qfull_apply (N i : ℕ) : Qfull N i = (if i = 0 then N else 0) + (if i = 1 then N else 0) := by
  simp only [Qfull, Finsupp.coe_add, Pi.add_apply]
  rcases i with _ | _ | i
  · simp
  · simp
  · rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega)]; simp

/-- Level of an ordered position in a state with only levels `0, 1`. -/
lemma level_two {N : ℕ} {Q : ℕ →₀ ℕ} (hQ0 : Q 0 = N) (hQ2 : ∀ i, 2 ≤ i → Q i = 0)
    {c : ℕ} (hc1 : 1 ≤ c) (hcN : c ≤ N) :
    level N Q c = if N + 1 ≤ Q 1 + c then 1 else 0 := by
  classical
  unfold level
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [Finset.mem_filter, Finsupp.mem_support_iff] at hi
    have hi2 : i < 2 := by
      by_contra h; push Not at h; exact hi.1 (hQ2 i h)
    interval_cases i
    · exact Nat.zero_le _
    · simp only [id, if_pos hi.2]; exact le_rfl
  · split_ifs with h
    · have hmem : 1 ∈ Q.support.filter (fun i => N + 1 ≤ Q i + c) := by
        rw [Finset.mem_filter, Finsupp.mem_support_iff]
        exact ⟨by omega, h⟩
      exact Finset.le_sup (f := id) hmem
    · exact Nat.zero_le _

lemma uniformPos_mem {N : ℕ} (hN : 1 ≤ N) (x : ℝ) : 1 ≤ uniformPos N x ∧ uniformPos N x ≤ N := by
  unfold uniformPos
  exact ⟨le_min (by omega) hN, min_le_right _ _⟩

/-- Number of "good" events among the first `n`: the departure position is among the top `M`. -/
noncomputable def goodCnt (N M : ℕ) (ξ : ℕ → ℕ → ℝ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun k => N + 1 ≤ M + uniformPos N (ξ (k + 1) 2))).card

lemma goodCnt_succ (N M : ℕ) (ξ : ℕ → ℕ → ℝ) (n : ℕ) :
    goodCnt N M ξ (n + 1) = goodCnt N M ξ n +
      (if N + 1 ≤ M + uniformPos N (ξ (n + 1) 2) then 1 else 0) := by
  classical
  unfold goodCnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma goodCnt_mono (N M : ℕ) (ξ : ℕ → ℕ → ℝ) : Monotone (goodCnt N M ξ) := by
  classical
  intro m n hmn
  unfold goodCnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr hmn))

/-- The pathwise bound `Q₁(n) ≤ max(M, N − G(n))` with no arrivals. -/
lemma path_bound {N M : ℕ} (hN : 1 ≤ N) (hM1 : 1 ≤ M) (hMN : M ≤ N) (pol : Scheme)
    (ξ : ℕ → ℕ → ℝ) (hξ : ∀ k, 0 ≤ ξ k 1) (n : ℕ) :
    let x := eventState N 1 0 pol (Qfull N) ξ n
    x.Q 0 = N ∧ (∀ i, 2 ≤ i → x.Q i = 0) ∧ x.Q 1 ≤ N ∧
      x.Q 1 ≤ max M (N - goodCnt N M ξ n) := by
  induction n with
  | zero =>
    simp only [eventState, Qfull_apply]
    refine ⟨by simp, fun i hi => ?_, by simp, ?_⟩
    · rw [if_neg (by omega), if_neg (by omega)]
    · simp [goodCnt]
  | succ n ih =>
    obtain ⟨h0, h2, h1, hb⟩ := ih
    set x := eventState N 1 0 pol (Qfull N) ξ n with hx
    have hstep : eventState N 1 0 pol (Qfull N) ξ (n + 1) =
        removeItem N (uniformPos N (ξ (n + 1) 2)) x := by
      show step N 1 0 pol (n + 1) (ξ (n + 1)) x = _
      unfold step
      rw [if_neg]
      unfold IsArrival
      have := hξ (n + 1)
      push Not
      nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
    simp only [hstep]
    obtain ⟨hc1, hcN⟩ := uniformPos_mem hN (ξ (n + 1) 2)
    set c := uniformPos N (ξ (n + 1) 2) with hc
    have hlev := level_two h0 h2 hc1 hcN
    rw [goodCnt_succ]
    rw [← hc]
    unfold removeItem
    split_ifs with hl hg hg
    · -- departure from level 1
      have hl1 : level N x.Q c = 1 := by rw [hlev] at hl ⊢; split_ifs at hl ⊢ <;> omega
      have hcond : N + 1 ≤ x.Q 1 + c := by
        rw [hlev] at hl; split_ifs at hl with h; exact h; omega
      simp only [hl1, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
      refine ⟨by simp [h0], fun i hi => ?_, by simp; omega, ?_⟩
      · rw [h2 i hi]; simp
      · simp only [if_true]
        rcases le_or_gt (x.Q 1) M with h | h
        · exact le_trans (by omega) (le_max_left _ _)
        · have : x.Q 1 ≤ N - goodCnt N M ξ n := by
            rcases le_total M (N - goodCnt N M ξ n) with h' | h'
            · rwa [max_eq_right h'] at hb
            · rw [max_eq_left h'] at hb; omega
          exact le_trans (by omega) (le_max_right _ _)
    · have hl1 : level N x.Q c = 1 := by rw [hlev] at hl ⊢; split_ifs at hl ⊢ <;> omega
      simp only [hl1, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
      refine ⟨by simp [h0], fun i hi => ?_, by simp; omega, ?_⟩
      · rw [h2 i hi]; simp
      · simp only [if_true, add_zero]
        exact le_trans (Nat.sub_le _ _) hb
    · refine ⟨h0, h2, h1, ?_⟩
      have hnot : ¬ N + 1 ≤ x.Q 1 + c := by
        intro h; rw [hlev, if_pos h] at hl; exact hl le_rfl
      rcases le_or_gt (x.Q 1) M with h | h
      · exact le_trans h (le_max_left _ _)
      · omega
    · refine ⟨h0, h2, h1, ?_⟩
      simpa using hb

end PowerOfDUniversality.Fluid.DisAux

namespace PowerOfDUniversality.Fluid.ChebAux
open PowerOfDUniversality.Fluid

/-- Moments of the exponential law: `∫ x^k d Exp(r) = k! / r^k` for `k ≥ 1`. -/
lemma integral_pow_expMeasure {r : ℝ} (hr : 0 < r) (k : ℕ) (hk : 1 ≤ k) :
    ∫ x, x ^ k ∂(expMeasure r) = (k.factorial : ℝ) / r ^ k := by
  unfold expMeasure gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (gammaPDF 1 r) from (measurable_gammaPDFReal 1 r).ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hfun : (fun x : ℝ => (gammaPDF 1 r x).toReal • x ^ k) =
      (Ioi (0 : ℝ)).indicator (fun x => r * (x ^ (((k : ℝ) + 1) - 1) * Real.exp (-(r * x)))) := by
    funext x
    rcases lt_trichotomy x 0 with hx | hx | hx
    · rw [indicator_of_notMem (by simp [hx.le]), gammaPDF_of_neg hx]
      simp
    · subst hx
      rw [indicator_of_notMem (by simp)]
      simp [zero_pow (by omega : k ≠ 0)]
    · rw [indicator_of_mem (by simpa using hx), gammaPDF_eq, if_pos hx.le,
        ENNReal.toReal_ofReal (by positivity)]
      simp only [Real.Gamma_one, Real.rpow_one, div_one, sub_self, Real.rpow_zero, mul_one,
        add_sub_cancel_right, Real.rpow_natCast, smul_eq_mul]
      ring
  rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr]
  have h1 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, Real.rpow_natCast, ← h1, Real.Gamma_nat_eq_factorial, one_div, inv_pow, pow_succ]
  field_simp

lemma integrable_pow_expMeasure {r : ℝ} (hr : 0 < r) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun x : ℝ => x ^ k) (expMeasure r) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_pow_expMeasure hr k hk]
  have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  exact div_ne_zero this (pow_ne_zero _ hr.ne')

lemma memLp_id_expMeasure {r : ℝ} (hr : 0 < r) : MemLp id 2 (expMeasure r) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    (by simpa using integrable_pow_expMeasure hr 2 (by norm_num))

lemma integral_id_expMeasure {r : ℝ} (hr : 0 < r) : ∫ x, id x ∂(expMeasure r) = 1 / r := by
  simpa using integral_pow_expMeasure hr 1 le_rfl

lemma variance_id_expMeasure {r : ℝ} (hr : 0 < r) : variance id (expMeasure r) = 1 / r ^ 2 := by
  have := isProbabilityMeasure_expMeasure hr
  rw [variance_eq_sub (memLp_id_expMeasure hr)]
  have h2 : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂(expMeasure r) = 2 / r ^ 2 := by
    simpa using integral_pow_expMeasure hr 2 (by norm_num)
  rw [h2, integral_id_expMeasure hr]
  field_simp
  ring

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {b : ℕ∞} {lam : ℝ}

lemma clock_memLp (hr : 0 < lam + N) (sys : System P N b lam) (j : ℕ) :
    MemLp (sys.ξ j 0) 2 P := by
  have h := memLp_id_expMeasure hr
  rw [← sys.law_clock j] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (sys.measurable_ξ j 0).aemeasurable).1 h

lemma clock_integral (hr : 0 < lam + N) (sys : System P N b lam) (j : ℕ) :
    ∫ ω, sys.ξ j 0 ω ∂P = 1 / (lam + N) := by
  rw [← integral_id_expMeasure hr, ← sys.law_clock j,
    integral_map (sys.measurable_ξ j 0).aemeasurable aestronglyMeasurable_id]
  rfl

lemma clock_variance (hr : 0 < lam + N) (sys : System P N b lam) (j : ℕ) :
    variance (sys.ξ j 0) P = 1 / (lam + N) ^ 2 := by
  rw [← variance_id_expMeasure hr, ← sys.law_clock j,
    variance_id_map (sys.measurable_ξ j 0).aemeasurable]

end

/-- Chebyshev for the event epochs (sums of i.i.d. Exp(r), r = lam + N). -/
theorem epoch_cheb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {b : ℕ∞} {lam : ℝ} (hN : 1 ≤ N) (hlam : 0 ≤ lam) (sys : System P N b lam)
    (m : ℕ) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ |BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω) m
        - m / (lam + N)|} ≤ ENNReal.ofReal (m / ((lam + N) ^ 2 * a ^ 2)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 0 < lam + N := by linarith
  set X : ℕ → Ω → ℝ := fun j => sys.ξ j 0 with hX
  set s : Finset ℕ := Finset.Icc 1 m with hs
  have hmem : ∀ j ∈ s, MemLp (X j) 2 P := fun j _ => clock_memLp hr sys j
  have hmean : P[∑ j ∈ s, X j] = m / (lam + N) := by
    rw [Finset.sum_fn, integral_finsetSum s (fun j hj => (hmem j hj).integrable one_le_two)]
    simp only [hX, clock_integral hr sys, Finset.sum_const, hs, Nat.card_Icc, nsmul_eq_mul]
    simp [div_eq_mul_inv]
  have hpair : Set.Pairwise (↑s) fun i j => X i ⟂ᵢ[P] X j := by
    intro i _ j _ hij
    exact sys.iIndep_ξ.indepFun (i := (i, 0)) (j := (j, 0)) (by simp [hij])
  have hvar : variance (∑ j ∈ s, X j) P = m / (lam + N) ^ 2 := by
    rw [IndepFun.variance_sum hmem hpair]
    simp only [hX, clock_variance hr sys, Finset.sum_const, hs, Nat.card_Icc, nsmul_eq_mul]
    simp [div_eq_mul_inv]
  have key := meas_ge_le_variance_div_sq (memLp_finsetSum' s hmem) ha
  rw [hmean, hvar] at key
  have hset : {ω | a ≤ |BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω) m
        - m / (lam + N)|} = {ω | a ≤ |(∑ j ∈ s, X j) ω - m / (lam + N)|} := by
    ext ω
    simp [BellWilliams2001.ThresholdPolicy.partialSum, hX, hs, Finset.sum_apply]
  rw [hset]
  refine key.trans_eq ?_
  rw [div_div]

open Classical in
/-- Chebyshev for the number of arrival marks among events 1..m (i.i.d. Bernoulli(lam/(lam+N))). -/
theorem arrival_cheb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {b : ℕ∞} {lam : ℝ} (hN : 1 ≤ N) (hlam : 0 ≤ lam) (sys : System P N b lam)
    (m : ℕ) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ |(((Finset.range m).filter (fun k => IsArrival N lam (fun r => sys.ξ (k + 1) r ω))).card : ℝ)
        - m * (lam / (lam + N))|} ≤ ENNReal.ofReal (m / a ^ 2) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 0 < lam + N := by linarith
  set A : Set ℝ := {x | (lam + N) * x < lam} with hA
  have hAm : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  set g : ℝ → ℝ := A.indicator 1 with hg
  have hgm : Measurable g := measurable_one.indicator hAm
  set Y : ℕ → Ω → ℝ := fun k => g ∘ sys.ξ (k + 1) 1 with hY
  set s : Finset ℕ := Finset.range m with hs
  have hYm : ∀ k, Measurable (Y k) := fun k => hgm.comp (sys.measurable_ξ _ _)
  have hbd : ∀ k ω, Y k ω ∈ Icc (0 : ℝ) 1 := by
    intro k ω
    simp only [hY, hg, Function.comp_apply, Set.indicator_apply]
    split_ifs <;> simp
  have hmem : ∀ k ∈ s, MemLp (Y k) 2 P := fun k _ =>
    MemLp.of_bound (hYm k).aestronglyMeasurable 1 (ae_of_all _ (fun ω => by
      have := hbd k ω
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2]))
  have hp1 : lam / (lam + N) ≤ 1 := (div_le_one hr).2 (by linarith)
  have hYmean : ∀ k, ∫ ω, Y k ω ∂P = lam / (lam + N) := by
    intro k
    have h1 : ∫ ω, Y k ω ∂P = ∫ x, g x ∂(P.map (sys.ξ (k + 1) 1)) := by
      rw [integral_map (sys.measurable_ξ _ _).aemeasurable hgm.aestronglyMeasurable]
      rfl
    rw [h1, sys.law_mark _ _ le_rfl, hg, integral_indicator_one hAm,
      measureReal_restrict_apply hAm]
    have hset : A ∩ Icc 0 1 = Ico 0 (lam / (lam + N)) := by
      ext x
      simp only [hA, mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico]
      rw [lt_div_iff₀ hr]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, by linarith⟩
      · rintro ⟨h1, h2⟩
        refine ⟨by linarith, h1, ?_⟩
        by_contra hc
        push Not at hc
        nlinarith
    rw [hset, Real.volume_real_Ico_of_le (by positivity), sub_zero]
  have hmean : P[∑ k ∈ s, Y k] = m * (lam / (lam + N)) := by
    rw [Finset.sum_fn, integral_finsetSum s (fun j hj => (hmem j hj).integrable one_le_two)]
    simp only [hYmean, Finset.sum_const, hs, Finset.card_range, nsmul_eq_mul]
  have hpair : Set.Pairwise (↑s) fun i j => Y i ⟂ᵢ[P] Y j := by
    intro i _ j _ hij
    exact (sys.iIndep_ξ.indepFun (i := (i + 1, 1)) (j := (j + 1, 1)) (by simp [hij])).comp
      hgm hgm
  have hvar : variance (∑ k ∈ s, Y k) P ≤ m := by
    rw [IndepFun.variance_sum hmem hpair]
    calc ∑ k ∈ s, variance (Y k) P ≤ ∑ k ∈ s, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := variance_le_sq_of_bounded (μ := P) (ae_of_all _ (hbd k)) (hYm k).aemeasurable
          norm_num at this
          linarith
      _ = m := by simp [hs]
  have key := meas_ge_le_variance_div_sq (memLp_finsetSum' s hmem) ha
  rw [hmean] at key
  have hset : {ω | a ≤ |(((Finset.range m).filter
        (fun k => IsArrival N lam (fun r => sys.ξ (k + 1) r ω))).card : ℝ)
        - m * (lam / (lam + N))|} = {ω | a ≤ |(∑ k ∈ s, Y k) ω - m * (lam / (lam + N))|} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [Finset.natCast_card_filter, Finset.sum_apply]
    congr! 3
  rw [hset]
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hvar (sq_nonneg a)

end PowerOfDUniversality.Fluid.ChebAux

namespace PowerOfDUniversality.Fluid.CadAux

open PowerOfDUniversality.Fluid

lemma renewalCount_toNat' (X : ℕ → ℝ) (t : ℝ) :
    (BellWilliams2001.ThresholdPolicy.renewalCount X t).toNat = sSup {n | X n ≤ t} := by
  unfold BellWilliams2001.ThresholdPolicy.renewalCount
  by_cases hb : BddAbove {n | X n ≤ t}
  · have key : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ((sSup {n | X n ≤ t} : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply iSup₂_le
        intro n hn
        exact_mod_cast le_csSup hb hn
      · rcases Set.eq_empty_or_nonempty {n | X n ≤ t} with he | hne
        · rw [he, csSup_empty]; simp
        · exact le_iSup₂_of_le (sSup {n | X n ≤ t}) (Nat.sSup_mem hne hb) le_rfl
    rw [key, ENat.toNat_natCast]
  · rw [csSup_of_not_bddAbove hb, csSup_empty]
    have : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      have : ¬ ∀ n, X n ≤ t → n ≤ m := fun h => hb ⟨m, h⟩
      push Not at this
      obtain ⟨n, hn, hmn⟩ := this
      exact le_iSup₂_of_le n hn (by exact_mod_cast hmn.le)
    rw [this]; rfl

lemma l1dist_self' (x : ℕ → ℝ) : l1dist x x = 0 := by
  simp [l1dist]

lemma count_right {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, {n | X n ≤ s} = {n | X n ≤ t} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hX.eventually_gt_atTop (t + 1))
  have h1 : ∀ᶠ s in 𝓝[≥] t, s < t + 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
  have h2 : ∀ᶠ s in 𝓝[≥] t, ∀ n ∈ Finset.range M, (X n ≤ s ↔ X n ≤ t) := by
    rw [Filter.eventually_all_finset]
    intro n _
    by_cases hn : X n ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨fun _ => hn, fun _ => hn.trans hs⟩
    · push Not at hn
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hn)] with s hs
      exact ⟨fun h => absurd (h.trans_lt hs) (lt_irrefl _), fun h => absurd h (not_le.mpr hn)⟩
  filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 hs3
  have hs3' : t ≤ s := hs3
  ext n
  simp only [mem_setOf_eq]
  by_cases hnM : n < M
  · exact hs2 n (Finset.mem_range.mpr hnM)
  · have := hM n (not_lt.mp hnM)
    constructor <;> intro h <;> linarith

lemma count_left {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, {n | X n ≤ s} = {n | X n < t} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hX.eventually_gt_atTop t)
  have h2 : ∀ᶠ s in 𝓝[<] t, ∀ n ∈ Finset.range M, (X n ≤ s ↔ X n < t) := by
    rw [Filter.eventually_all_finset]
    intro n _
    by_cases hn : X n < t
    · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hn)] with s hs
      exact ⟨fun _ => hn, fun _ => hs.le⟩
    · push Not at hn
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < t := hs
      exact ⟨fun h => absurd (h.trans_lt hs') (not_lt.mpr hn), fun h => absurd h (not_lt.mpr hn)⟩
  filter_upwards [h2, self_mem_nhdsWithin] with s hs2 hs3
  have hs3' : s < t := hs3
  ext n
  simp only [mem_setOf_eq]
  by_cases hnM : n < M
  · exact hs2 n (Finset.mem_range.mpr hnM)
  · have := hM n (not_lt.mp hnM)
    constructor <;> intro h <;> linarith

/-- A path that is a function of the counting process of a sequence tending to `+∞` is càdlàg. -/
lemma isCadlagL1_of_count {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (g : ℕ → ℕ → ℝ) :
    IsCadlagL1 (fun t => g (sSup {n | X n ≤ t})) := by
  refine ⟨fun t _ => ?_, fun t _ => ⟨g (sSup {n | X n < t}), ?_⟩⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [count_right hX t] with s hs
    rw [hs, l1dist_self']
  · apply tendsto_const_nhds.congr'
    filter_upwards [count_left hX t] with s hs
    rw [hs, l1dist_self']

lemma partialSum_mono {x : ℕ → ℝ} (h0 : ∀ j, 0 ≤ x j) :
    Monotone (BellWilliams2001.ThresholdPolicy.partialSum x) := by
  intro m n hmn
  unfold BellWilliams2001.ThresholdPolicy.partialSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hmn)
    (fun i _ _ => h0 i)

lemma tendsto_partialSum {x : ℕ → ℝ} (h0 : ∀ j, 0 ≤ x j) (hf : ∃ᶠ j in atTop, 1 ≤ x (j + 1)) :
    Tendsto (BellWilliams2001.ThresholdPolicy.partialSum x) atTop atTop := by
  have hK : ∀ K : ℕ, ∃ n, (K : ℝ) ≤ BellWilliams2001.ThresholdPolicy.partialSum x n := by
    intro K
    induction K with
    | zero => exact ⟨0, by simp [BellWilliams2001.ThresholdPolicy.partialSum]⟩
    | succ K ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨j, hjn, hj⟩ := Filter.frequently_atTop.mp hf n
      refine ⟨j + 1, ?_⟩
      have hsub : insert (j + 1) (Finset.Icc 1 n) ⊆ Finset.Icc 1 (j + 1) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with h | h
        · subst h; simp
        · simp only [Finset.mem_Icc] at h ⊢; omega
      have hnot : j + 1 ∉ Finset.Icc 1 n := by simp; omega
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => h0 i)
      rw [Finset.sum_insert hnot] at this
      unfold BellWilliams2001.ThresholdPolicy.partialSum at hn ⊢
      push_cast
      linarith
  refine (partialSum_mono h0).tendsto_atTop_atTop fun B => ?_
  obtain ⟨n, hn⟩ := hK ⌈B⌉₊
  exact ⟨n, (Nat.le_ceil B).trans hn⟩

lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

lemma expMeasure_Ici_one_ne_zero {r : ℝ} (hr : 0 < r) : expMeasure r (Ici 1) ≠ 0 := by
  haveI := isProbabilityMeasure_expMeasure hr
  have h1 : expMeasure r (Iic 1) = ENNReal.ofReal (1 - Real.exp (-(r * 1))) := by
    rw [← ofReal_cdf, cdf_expMeasure_eq hr, if_pos zero_le_one]
  have h2 : expMeasure r (Iic 1)ᶜ = 1 - ENNReal.ofReal (1 - Real.exp (-(r * 1))) := by
    rw [prob_compl_eq_one_sub measurableSet_Iic, h1]
  have h3 : (Iic (1 : ℝ))ᶜ ⊆ Ici 1 := by
    intro x hx; simp only [mem_compl_iff, mem_Iic, not_le] at hx; exact hx.le
  intro h0
  have h4 := measure_mono (μ := expMeasure r) h3
  rw [h0, h2, nonpos_iff_eq_zero, tsub_eq_zero_iff_le, ENNReal.one_le_ofReal] at h4
  have := Real.exp_pos (-(r * 1))
  linarith

lemma ae_tendsto_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {b : ℕ∞} {lam : ℝ} (hN : 1 ≤ N) (hlam : 0 ≤ lam)
    (sys : System P N b lam) :
    ∀ᵐ ω ∂P, Tendsto (BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω))
      atTop atTop := by
  have hr : 0 < lam + N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hnonneg : ∀ᵐ ω ∂P, ∀ j, 0 ≤ sys.ξ j 0 ω := by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    have : {ω | ¬ 0 ≤ sys.ξ j 0 ω} = sys.ξ j 0 ⁻¹' Iio 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply (sys.measurable_ξ j 0) measurableSet_Iio, sys.law_clock j]
    exact expMeasure_Iio_zero _
  set s : ℕ → Set Ω := fun j => {ω | 1 ≤ sys.ξ (j + 1) 0 ω} with hs
  have hsm : ∀ j, MeasurableSet (s j) := fun j =>
    measurableSet_le measurable_const (sys.measurable_ξ (j + 1) 0)
  have hPs : ∀ j, P (s j) = expMeasure (lam + N) (Ici 1) := by
    intro j
    have : s j = sys.ξ (j + 1) 0 ⁻¹' Ici 1 := by ext ω; simp [hs]
    rw [this, ← Measure.map_apply (sys.measurable_ξ (j + 1) 0) measurableSet_Ici,
      sys.law_clock (j + 1)]
  have hind : iIndepSet s P := by
    have hf := sys.iIndep_ξ.precomp (g := fun j : ℕ => (j + 1, 0))
      (fun a b h => by simpa using congrArg Prod.fst h)
    rw [iIndepFun_iff_iIndep] at hf
    rw [iIndepSet_iff, ]
    intro S f hf'
    rw [iIndep_iff] at hf
    apply hf S
    intro i hi
    have hle : MeasurableSpace.generateFrom {s i} ≤
        MeasurableSpace.comap (sys.ξ (i + 1) 0) inferInstance := by
      apply MeasurableSpace.generateFrom_le
      intro u hu
      rw [mem_singleton_iff] at hu
      subst hu
      exact ⟨Ici 1, measurableSet_Ici, by ext ω; simp [hs]⟩
    exact hle _ (hf' i hi)
  have hsum : ∑' j, P (s j) = ∞ := by
    simp_rw [hPs]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (expMeasure_Ici_one_ne_zero hr)
  have hlim := measure_limsup_eq_one hsm hind hsum
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    rw [ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hsm).nullMeasurableSet, hlim, measure_univ]
  filter_upwards [hnonneg, hae] with ω h0 hω
  apply tendsto_partialSum h0
  rw [mem_limsup_iff_frequently_mem] at hω
  exact hω

end PowerOfDUniversality.Fluid.CadAux

namespace PowerOfDUniversality.Fluid.DisAux2

open PowerOfDUniversality.Fluid PowerOfDUniversality.Fluid.DisAux
  PowerOfDUniversality.Fluid.ChebAux PowerOfDUniversality.Fluid.CadAux

open Classical in
/-- Chebyshev for the number of marks (coordinate `r ≥ 1`) falling in a fixed set `A`. -/
theorem mark_cheb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {b : ℕ∞} {lam : ℝ} (sys : System P N b lam) {r : ℕ} (hr : 1 ≤ r)
    {A : Set ℝ} (hAm : MeasurableSet A) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ |(((Finset.range m).filter (fun k => sys.ξ (k + 1) r ω ∈ A)).card : ℝ)
        - m * (volume.restrict (Icc (0 : ℝ) 1)).real A|} ≤ ENNReal.ofReal (m / a ^ 2) := by
  set p := (volume.restrict (Icc (0 : ℝ) 1)).real A with hp
  set g : ℝ → ℝ := A.indicator 1 with hg
  have hgm : Measurable g := measurable_one.indicator hAm
  set Y : ℕ → Ω → ℝ := fun k => g ∘ sys.ξ (k + 1) r with hY
  set s : Finset ℕ := Finset.range m with hs
  have hYm : ∀ k, Measurable (Y k) := fun k => hgm.comp (sys.measurable_ξ _ _)
  have hbd : ∀ k ω, Y k ω ∈ Icc (0 : ℝ) 1 := by
    intro k ω
    simp only [hY, hg, Function.comp_apply, Set.indicator_apply]
    split_ifs <;> simp
  have hmem : ∀ k ∈ s, MemLp (Y k) 2 P := fun k _ =>
    MemLp.of_bound (hYm k).aestronglyMeasurable 1 (ae_of_all _ (fun ω => by
      have := hbd k ω
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2]))
  have hYmean : ∀ k, ∫ ω, Y k ω ∂P = p := by
    intro k
    have h1 : ∫ ω, Y k ω ∂P = ∫ x, g x ∂(P.map (sys.ξ (k + 1) r)) := by
      rw [integral_map (sys.measurable_ξ _ _).aemeasurable hgm.aestronglyMeasurable]
      rfl
    rw [h1, sys.law_mark _ _ hr, hg, integral_indicator_one hAm]
  have hmean : P[∑ k ∈ s, Y k] = m * p := by
    rw [Finset.sum_fn, integral_finsetSum s (fun j hj => (hmem j hj).integrable one_le_two)]
    simp only [hYmean, Finset.sum_const, hs, Finset.card_range, nsmul_eq_mul]
  have hpair : Set.Pairwise (↑s) fun i j => Y i ⟂ᵢ[P] Y j := by
    intro i _ j _ hij
    exact (sys.iIndep_ξ.indepFun (i := (i + 1, r)) (j := (j + 1, r)) (by simp [hij])).comp
      hgm hgm
  have hvar : variance (∑ k ∈ s, Y k) P ≤ m := by
    rw [IndepFun.variance_sum hmem hpair]
    calc ∑ k ∈ s, variance (Y k) P ≤ ∑ k ∈ s, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := variance_le_sq_of_bounded (μ := P) (ae_of_all _ (hbd k)) (hYm k).aemeasurable
          norm_num at this
          linarith
      _ = m := by simp [hs]
  have key := meas_ge_le_variance_div_sq (memLp_finsetSum' s hmem) ha
  rw [hmean] at key
  have hset : {ω | a ≤ |(((Finset.range m).filter (fun k => sys.ξ (k + 1) r ω ∈ A)).card : ℝ)
        - m * p|} = {ω | a ≤ |(∑ k ∈ s, Y k) ω - m * p|} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [Finset.natCast_card_filter, Finset.sum_apply]
    congr! 3
  rw [hset]
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hvar (sq_nonneg a)

/-- With all servers initially busy and no arrivals, at time `1` at most `7/8` of the servers are
still busy, except on an event of probability `≤ 80/N`. -/
theorem key_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 2 ≤ N) (sys : System P N 1 0) (hQ : ∀ ω, sys.Q0 ω = Qfull N) (pol : Scheme) :
    P {ω | (7 : ℝ) / 8 < sys.fluid pol ω 1 1} ≤ ENNReal.ofReal (80 / N) := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set M : ℕ := (N + 1) / 2 with hM
  have hM1 : 1 ≤ M := by omega
  have hMN : M ≤ N := by omega
  have h2M : N ≤ 2 * M := by omega
  have h2M' : 2 * M ≤ N + 1 := by omega
  have hMr : (N : ℝ) ≤ 2 * M := by exact_mod_cast h2M
  have hMr' : 2 * (M : ℝ) ≤ N + 1 := by exact_mod_cast h2M'
  set A : Set ℝ := {u | N + 1 ≤ M + uniformPos N u} with hA
  have hAm : MeasurableSet A := by
    refine measurableSet_le measurable_const (measurable_const.add ?_)
    unfold uniformPos
    exact Measurable.min ((Nat.measurable_floor.comp (measurable_const.mul measurable_id)).add_const _)
      measurable_const
  set p := (volume.restrict (Icc (0 : ℝ) 1)).real A with hp
  have hpM : (M : ℝ) / N ≤ p := by
    have hsub : Icc (((N - M : ℕ) : ℝ) / N) 1 ⊆ A ∩ Icc 0 1 := by
      intro u hu
      have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
      refine ⟨?_, hu0, hu.2⟩
      show N + 1 ≤ M + uniformPos N u
      unfold uniformPos
      have hfl : N - M ≤ ⌊(N : ℝ) * u⌋₊ := by
        apply Nat.le_floor
        have := hu.1
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      omega
    have := measureReal_mono (μ := volume) hsub (by
      exact (measure_mono inter_subset_right).trans_lt (by simp) |>.ne)
    rw [Real.volume_real_Icc_of_le (by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le N M)] at this
    rw [hp, measureReal_restrict_apply hAm]
    rw [Nat.cast_sub hMN] at this
    have e : 1 - ((N : ℝ) - M) / N = M / N := by field_simp; ring
    linarith
  set m : ℕ := M with hm
  -- good event
  have hgood : ∀ᵐ ω ∂P, (∀ k, 0 ≤ sys.ξ k 1 ω) ∧
      Tendsto (BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω)) atTop atTop := by
    refine (ae_all_iff.mpr fun k => ?_).and (ae_tendsto_partialSum hN1 le_rfl sys)
    rw [ae_iff]
    have : {ω | ¬ 0 ≤ sys.ξ k 1 ω} = sys.ξ k 1 ⁻¹' Iio 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (sys.measurable_ξ k 1) measurableSet_Iio, sys.law_mark k 1 le_rfl,
      Measure.restrict_apply measurableSet_Iio]
    have : Iio (0 : ℝ) ∩ Icc 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2.1]
    rw [this, measure_empty]
  set B1 := {ω | (1 : ℝ) / 4 ≤ |BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω) m
        - m / (0 + N)|} with hB1
  set B2 := {ω | (N : ℝ) / 8 ≤ |(((Finset.range m).filter (fun k => sys.ξ (k + 1) 2 ω ∈ A)).card : ℝ)
        - m * p|} with hB2
  set Gd := {ω | (∀ k, 0 ≤ sys.ξ k 1 ω) ∧
      Tendsto (BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω)) atTop atTop}
    with hGd
  have hsub : {ω | (7 : ℝ) / 8 < sys.fluid pol ω 1 1} ⊆ Gdᶜ ∪ B1 ∪ B2 := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
    obtain ⟨⟨hG, h1⟩, h2⟩ := hcon
    simp only [hB1, hB2, mem_setOf_eq, not_le] at h1 h2
    obtain ⟨hξ, hX⟩ := hG
    set X := BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω) with hX'
    -- count at time 1 is at least m
    have hXm : X m ≤ 1 := by
      have hmN : (m : ℝ) / (0 + N) ≤ 3 / 4 := by
        rw [zero_add, div_le_iff₀ (by positivity)]; linarith
      have := (abs_lt.mp h1).2; linarith
    have hbdd : BddAbove {n | X n ≤ 1} := by
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hX.eventually_gt_atTop 1)
      exact ⟨K, fun n hn => by by_contra h; push Not at h; linarith [hK n h.le, hn.out]⟩
    have hcount : m ≤ sys.count ω 1 := by
      have : sys.count ω 1 = sSup {n | X n ≤ 1} := by
        unfold System.count eventCount; exact renewalCount_toNat' _ _
      rw [this]; exact le_csSup hbdd hXm
    -- many good events among the first m
    have hcard : goodCnt N M (sys.marks ω) m =
        ((Finset.range m).filter (fun k => sys.ξ (k + 1) 2 ω ∈ A)).card := by
      unfold goodCnt; rfl
    have hG8 : (N : ℝ) / 8 < goodCnt N M (sys.marks ω) m := by
      rw [hcard]
      have := (abs_lt.mp h2).1
      have hmp : (N : ℝ) / 4 ≤ m * p := by
        have hp0 : (M : ℝ) / N * M ≤ p * M := mul_le_mul_of_nonneg_right hpM (by positivity)
        have : (N : ℝ) / 4 ≤ (M : ℝ) / N * M := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
        rw [hm]; linarith
      linarith
    obtain ⟨_, _, _, hb⟩ := path_bound hN1 hM1 hMN pol (sys.marks ω) (fun k => hξ k) (sys.count ω 1)
    have hgm := goodCnt_mono N M (sys.marks ω) hcount
    have hfl : sys.fluid pol ω 1 1 =
        ((eventState N 1 0 pol (Qfull N) (sys.marks ω) (sys.count ω 1)).Q 1 : ℝ) / N := by
      simp only [System.fluid, System.occ, System.stateSeq, hQ ω]
    simp only [mem_setOf_eq, hfl] at hω
    rw [lt_div_iff₀ (by positivity)] at hω
    set q := (eventState N 1 0 pol (Qfull N) (sys.marks ω) (sys.count ω 1)).Q 1
    set g := goodCnt N M (sys.marks ω) (sys.count ω 1)
    have hgr : (N : ℝ) / 8 < g := lt_of_lt_of_le hG8 (by exact_mod_cast hgm)
    rcases le_total M (N - g) with h' | h'
    · rw [max_eq_right h'] at hb
      have : (q : ℝ) ≤ N - g := by
        have : q + g ≤ N := by omega
        have : (q : ℝ) + g ≤ N := by exact_mod_cast this
        linarith
      linarith
    · rw [max_eq_left h'] at hb
      have : (q : ℝ) ≤ M := by exact_mod_cast hb
      linarith
  have hP0 : P Gdᶜ = 0 := by
    have h := ae_iff.mp hgood
    rw [hGd, compl_setOf]
    exact h
  have hb1 : P B1 ≤ ENNReal.ofReal (16 / N) := by
    refine (epoch_cheb hN1 le_rfl sys m (by norm_num : (0 : ℝ) < 1 / 4)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [zero_add, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) ≤ N := by exact_mod_cast hMN
    nlinarith
  have hb2 : P B2 ≤ ENNReal.ofReal (64 / N) := by
    have hb2' := mark_cheb sys (r := 2) (by norm_num) hAm m (a := (N : ℝ) / 8) (by positivity)
    refine le_trans (le_of_eq ?_) (hb2'.trans (ENNReal.ofReal_le_ofReal ?_))
    · congr 1
      rw [hB2]
      congr!
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) ≤ N := by exact_mod_cast hMN
    nlinarith
  calc P {ω | (7 : ℝ) / 8 < sys.fluid pol ω 1 1} ≤ P (Gdᶜ ∪ B1 ∪ B2) := measure_mono hsub
    _ ≤ P Gdᶜ + P B1 + P B2 := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ 0 + ENNReal.ofReal (16 / N) + ENNReal.ofReal (64 / N) := by rw [hP0]; gcongr
    _ = ENNReal.ofReal (80 / N) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end PowerOfDUniversality.Fluid.DisAux2

universe u

namespace PowerOfDUniversality.Fluid.DisAux3

open PowerOfDUniversality.Fluid PowerOfDUniversality.Fluid.DisAux PowerOfDUniversality.Fluid.DisAux2

/-- The clock/mark laws for system `j`, coordinate `(j, k, r)`. -/
noncomputable def lawOf (i : ULift.{u} (ℕ × ℕ × ℕ)) : Measure ℝ :=
  if i.down.2.2 = 0 then expMeasure ((i.down.1 : ℝ) + 1) else volume.restrict (Icc (0 : ℝ) 1)

instance isProb_lawOf (i : ULift.{u} (ℕ × ℕ × ℕ)) : IsProbabilityMeasure (lawOf i) := by
  unfold lawOf
  split_ifs
  · exact isProbabilityMeasure_expMeasure (by positivity)
  · exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-- The initial fluid state `(1, 1, 0, 0, …)`. -/
noncomputable def qfull : ℕ → ℝ := fun i => if i ≤ 1 then 1 else 0

lemma qfull_mem : qfull ∈ FluidSpace 1 := by
  refine ⟨by simp [qfull], fun i _ => ?_, fun i j hi hij => ?_, fun i hi => ?_, ?_⟩
  · unfold qfull; split_ifs <;> norm_num
  · unfold qfull; split_ifs <;> first | omega | norm_num
  · have : 1 < i := by exact_mod_cast hi
    simp [qfull, show ¬ i ≤ 1 by omega]
  · apply summable_of_ne_finset_zero (s := Finset.range 2)
    intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [qfull, show ¬ i ≤ 1 by omega]

lemma scaled_full (N : ℕ) (hN : 1 ≤ N) : scaledOcc N (Qfull N) = qfull := by
  funext i
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [scaledOcc, Qfull_apply, qfull]
  rcases i with _ | _ | i
  · simp [hN']
  · simp [hN']
  · simp

end PowerOfDUniversality.Fluid.DisAux3

open PowerOfDUniversality.Fluid PowerOfDUniversality.Fluid.DisAux PowerOfDUniversality.Fluid.DisAux2
  PowerOfDUniversality.Fluid.DisAux3

theorem solution : ¬ (∀ (b : ℕ∞) (hb : 1 ≤ b) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (lamN : ℕ → ℝ) (hlamN : ∀ j, 0 ≤ lamN j)
    (hlim : Tendsto (fun j => lamN j / ((j : ℝ) + 1)) atTop (𝓝 lam))
    (d : ℕ → ℕ) (hd : ∀ j, 1 ≤ d j ∧ d j ≤ j + 1) (hdinf : Tendsto d atTop atTop)
    (qinf : ℕ → ℝ) (hqinf : qinf ∈ FluidSpace b) (Q0 : ℕ → ℕ →₀ ℕ)
    (hQ0 : Tendsto (fun j => l1dist (scaledOcc (j + 1) (Q0 j)) qinf) atTop (𝓝 0))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : ∀ j, System P (j + 1) b (lamN j)) (hsys : ∀ j ω, (sys j).Q0 ω = Q0 j),
    SubseqFluidLimit P b lam qinf (fun j ω t => (sys j).fluid (jsqd (j + 1) (d j)) ω t)) := by
  intro H
  obtain ⟨Ω, mΩ, P, X, hXm, hlaw, hind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : ULift.{0} (ℕ × ℕ × ℕ) => ℝ) lawOf
  let sys : ∀ j, System P (j + 1) 1 ((fun _ => (0 : ℝ)) j) := fun j =>
    { ξ := fun k r => X ⟨(j, k, r)⟩
      Q0 := fun _ => Qfull (j + 1)
      measurable_ξ := fun k r => hXm _
      iIndep_ξ := hind.precomp (g := fun p : ℕ × ℕ => (⟨(j, p.1, p.2)⟩ : ULift (ℕ × ℕ × ℕ)))
        (fun p q h => by
          have := congrArg ULift.down h
          simp only [Prod.mk.injEq] at this
          exact Prod.ext this.2.1 this.2.2)
      law_clock := fun k => by
        rw [(hlaw _).map_eq]
        simp only [lawOf, if_pos rfl]
        congr 1; push_cast; ring
      law_mark := fun k r hr => by
        rw [(hlaw _).map_eq]
        simp only [lawOf, if_neg (show ¬ r = 0 by omega)]
      measurable_Q0 := fun _ => measurable_const
      isOccupancy_Q0 := fun _ => by
        refine ⟨by simp [Qfull_apply], fun i j hij => ?_, fun i hi => ?_⟩
        · simp only [Qfull_apply]
          rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp <;> omega
        · have : 1 < i := by exact_mod_cast hi
          rw [Qfull_apply, if_neg (by omega), if_neg (by omega)]
      indep_Q0 := indepFun_const_left _ _ }
  have hS := H 1 le_rfl 0 le_rfl (by norm_num) (fun _ => 0) (fun _ => le_rfl)
    (by simp) (fun j => j + 1) (fun j => ⟨by omega, le_rfl⟩) (tendsto_add_atTop_nat 1)
    qfull qfull_mem (fun j => Qfull (j + 1))
    (by
      have : (fun j => l1dist (scaledOcc (j + 1) (Qfull (j + 1))) qfull) = fun _ => 0 := by
        funext j; rw [scaled_full _ (by omega)]; simp [l1dist]
      rw [this]; exact tendsto_const_nhds)
    P sys (fun j ω => rfl)
  obtain ⟨ψ, hψ, Ω', mΩ', P', q, hP', hq, Ω'', m'', P'', Y, Ylim, hP'', hY, hYlim, _, hae⟩ :=
    hS id strictMono_id
  -- the limit is constant at `(t, i) = (1, 1)`
  have hq1 : ∀ᵐ ω' ∂P', q ω' 1 1 = 1 := by
    filter_upwards [hq] with ω' hω'
    have := (hω'.2 1 le_rfl le_rfl 1 zero_le_one).2.2
    simpa [qfull] using this
  have hmeasE : MeasurableSet {f : ℝ≥0 → ℕ → ℝ | f 1 1 ≠ 1} :=
    (measurableSet_singleton 1).compl.preimage
      ((measurable_pi_apply 1).comp (measurable_pi_apply (1 : ℝ≥0)))
  have hYl1 : ∀ᵐ ω ∂P'', Ylim ω 1 1 = 1 := by
    rw [ae_iff]
    have h := hYlim.measure_mem_eq hmeasE
    simp only [preimage_setOf_eq, NNReal.coe_one] at h
    rw [h, ← ae_iff]
    exact hq1
  -- the prelimit at `(1, 1)` exceeds `7/8` with small probability
  have hmeasF : MeasurableSet {f : ℝ≥0 → ℕ → ℝ | (7 : ℝ) / 8 < f 1 1} :=
    measurableSet_lt measurable_const ((measurable_pi_apply 1).comp (measurable_pi_apply (1 : ℝ≥0)))
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp hY
  have hsmall : ∀ n, n0 ≤ n → 1 ≤ ψ n →
      P'' {ω | (7 : ℝ) / 8 < Y n ω 1 1} ≤ ENNReal.ofReal (80 / ((ψ n : ℝ) + 1)) := by
    intro n hn hψn
    have h := (hn0 n hn).measure_mem_eq hmeasF
    simp only [preimage_setOf_eq, NNReal.coe_one] at h
    rw [h]
    have := key_prob (N := ψ n + 1) (by omega) (sys (ψ n)) (fun _ => rfl)
      (jsqd (ψ n + 1) (ψ n + 1))
    simpa using this
  -- a.s. convergence of `Y n 1 1` to `1`
  have hconv : ∀ᵐ ω ∂P'', ∀ᶠ n in atTop, (7 : ℝ) / 8 < Y n ω 1 1 := by
    filter_upwards [hae, hYl1] with ω hω h1
    have ht := hω 1 zero_le_one
    have hev := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 8)))
    filter_upwards [hev] with n hn
    have hle : ENNReal.ofReal |Y n ω 1 1 - Ylim ω 1 1| ≤ supDistL1 (Y n ω) (Ylim ω) 1 := by
      refine le_trans ?_ (le_iSup₂ (f := fun s _ => l1dist (Y n ω s) (Ylim ω s)) (1 : ℝ)
        ⟨zero_le_one, le_rfl⟩)
      exact ENNReal.le_tsum (f := fun i => ENNReal.ofReal |Y n ω 1 i - Ylim ω 1 i|) 1
    have := lt_of_le_of_lt hle hn
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num), h1] at this
    have := (abs_lt.mp this).1
    linarith
  -- contradiction
  have hnull : ∀ K, P'' (⋂ n ∈ Ici K, {ω | (7 : ℝ) / 8 < Y n ω 1 1}) = 0 := by
    intro K
    apply le_antisymm _ zero_le
    have hlim : Tendsto (fun n => ENNReal.ofReal (80 / ((ψ n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have h1 : Tendsto (fun n => (ψ n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1
          (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)
      exact tendsto_const_nhds.div_atTop h1
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (max K (max n0 1))] with n hn
    have hψn : 1 ≤ ψ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hn)
      (hψ.id_le n)
    refine le_trans (measure_mono ?_) (hsmall n (le_trans (le_trans (le_max_left _ _)
      (le_max_right _ _)) hn) hψn)
    exact biInter_subset_of_mem (le_trans (le_max_left _ _) hn)
  have hU : P'' (⋃ K, ⋂ n ∈ Ici K, {ω | (7 : ℝ) / 8 < Y n ω 1 1}) = 0 :=
    measure_iUnion_null hnull
  have hall : ∀ᵐ ω ∂P'', ω ∈ ⋃ K, ⋂ n ∈ Ici K, {ω | (7 : ℝ) / 8 < Y n ω 1 1} := by
    filter_upwards [hconv] with ω hω
    obtain ⟨K, hK⟩ := eventually_atTop.mp hω
    exact mem_iUnion.mpr ⟨K, mem_iInter₂.mpr fun n hn => hK n hn⟩
  have : P'' univ ≤ 0 := by
    have h1 := ae_iff.mp hall
    calc P'' univ ≤ P'' (⋃ K, ⋂ n ∈ Ici K, {ω | (7 : ℝ) / 8 < Y n ω 1 1}) +
          P'' {ω | ¬ ω ∈ ⋃ K, ⋂ n ∈ Ici K, {ω | (7 : ℝ) / 8 < Y n ω 1 1}} := by
          refine le_trans (measure_mono ?_) (measure_union_le _ _)
          intro ω _
          by_cases h : ω ∈ ⋃ K, ⋂ n ∈ Ici K, {ω | (7 : ℝ) / 8 < Y n ω 1 1}
          · exact Or.inl h
          · exact Or.inr h
      _ = 0 := by rw [hU, h1, add_zero]
  simp at this

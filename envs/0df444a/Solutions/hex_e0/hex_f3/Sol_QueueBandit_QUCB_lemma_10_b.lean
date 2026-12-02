-- Prove2me | solution 1 for QueueBandit.QUCB.lemma_10_b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:46:39.965655+00:00
-- url     : https://prove2.me/submissions/dbf212d0-ef3b-4aa3-8607-1af263ede757

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-! ### The initial law has mass at most one -/

theorem rho_nonneg (I : Instance U K) (u : Fin U) : 0 ≤ I.rho u := by
  have h1 := I.lam_nonneg u
  have h2 := I.lam_le_one u
  have h3 := I.mu_le_one u (I.kstar u)
  have h4 := I.stable u
  unfold Instance.rho Instance.muStar
  apply div_nonneg
  · exact mul_nonneg h1 (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

theorem rho_le_one (I : Instance U K) (u : Fin U) : I.rho u ≤ 1 := by
  have h1 := I.lam_nonneg u
  have h3 := I.mu_le_one u (I.kstar u)
  have h4 := I.stable u
  unfold Instance.rho Instance.muStar
  have hpos : 0 < (1 - I.lam u) * I.mu u (I.kstar u) := mul_pos (by linarith) (by linarith)
  rw [div_le_one hpos]
  nlinarith

theorem geom_partial (r : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 - r) * r ^ n = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem initLaw_univ_le (I : Instance U K) : I.initLaw Set.univ ≤ 1 := by
  classical
  rw [Instance.initLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let N : ℕ := F.sup (fun q => Finset.univ.sup q) + 1
  have hsub : F ⊆ Fintype.piFinset (fun _ : Fin U => Finset.range N) := by
    intro q hq
    rw [Fintype.mem_piFinset]
    intro u
    rw [Finset.mem_range]
    have h1 : q u ≤ Finset.univ.sup q := Finset.le_sup (f := q) (Finset.mem_univ u)
    have h2 : Finset.univ.sup q ≤ F.sup (fun q => Finset.univ.sup q) :=
      Finset.le_sup (f := fun q => Finset.univ.sup q) hq
    omega
  have hnn : ∀ q : Fin U → ℕ, 0 ≤ ∏ u, (1 - I.rho u) * I.rho u ^ q u := by
    intro q
    exact Finset.prod_nonneg fun u _ =>
      mul_nonneg (by linarith [rho_le_one I u]) (pow_nonneg (rho_nonneg I u) _)
  calc ∑ q ∈ F, ENNReal.ofReal (∏ u, (1 - I.rho u) * I.rho u ^ q u)
      ≤ ∑ q ∈ Fintype.piFinset (fun _ : Fin U => Finset.range N),
          ENNReal.ofReal (∏ u, (1 - I.rho u) * I.rho u ^ q u) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal (∑ q ∈ Fintype.piFinset (fun _ : Fin U => Finset.range N),
          ∏ u, (1 - I.rho u) * I.rho u ^ q u) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => hnn q)]
    _ = ENNReal.ofReal (∏ u : Fin U, ∑ n ∈ Finset.range N, (1 - I.rho u) * I.rho u ^ n) := by
        rw [Finset.prod_univ_sum]
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        apply Finset.prod_le_one
        · intro u _
          exact Finset.sum_nonneg fun n _ =>
            mul_nonneg (by linarith [rho_le_one I u]) (pow_nonneg (rho_nonneg I u) _)
        · intro u _
          rw [geom_partial]
          linarith [pow_nonneg (rho_nonneg I u) N]
    _ = 1 := ENNReal.ofReal_one

/-! ### The seed measure -/

theorem uniformFin_univ (hK : 1 ≤ K) : uniformFin K Set.univ = 1 := by
  simp only [uniformFin, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  simp only [ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : K ≠ 0)) (ENNReal.natCast_ne_top K)

instance uniformFin_prob (K : ℕ) [NeZero K] : IsProbabilityMeasure (uniformFin K) :=
  ⟨uniformFin_univ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne K))⟩

instance seedLaw_prob [NeZero K] : IsProbabilityMeasure (seedLaw U K) := by
  unfold seedLaw; infer_instance

/-- The law of the whole seed sequence. -/
noncomputable abbrev μs (U K : ℕ) : Measure (ℕ → Seed U K) :=
  Measure.infinitePi fun _ : ℕ => seedLaw U K

/-- An event that only depends on the seeds has `I.P`-probability at most its seed probability. -/
theorem P_le_seed [NeZero K] (I : Instance U K) (T : Set (ℕ → Seed U K)) :
    I.P {ω : Ω U K | ω.2 ∈ T} ≤ μs U K T := by
  have hset : {ω : Ω U K | ω.2 ∈ T} = Set.univ ×ˢ T := by ext ω; simp
  rw [hset, Instance.P, Measure.prod_prod]
  calc I.initLaw Set.univ * μs U K T ≤ 1 * μs U K T := by
        gcongr; exact initLaw_univ_le I
    _ = μs U K T := one_mul _

instance P_finite [NeZero K] (I : Instance U K) : IsFiniteMeasure I.P := by
  constructor
  rw [Instance.P, ← Set.univ_prod_univ, Measure.prod_prod]
  calc I.initLaw Set.univ * (Measure.infinitePi fun _ : ℕ => seedLaw U K) Set.univ
      ≤ 1 * 1 := by
        gcongr
        · exact initLaw_univ_le I
        · exact prob_le_one
    _ < ⊤ := by simp

theorem P_real_le_seed [NeZero K] (I : Instance U K) (T : Set (ℕ → Seed U K)) :
    I.P.real {ω : Ω U K | ω.2 ∈ T} ≤ (μs U K).real T := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (P_le_seed I T)

/-! ### Bernoulli coordinates of one seed -/

/-- The arrival indicator of queue `u` read from one seed. -/
noncomputable def aS (I : Instance U K) (u : Fin U) (s : Seed U K) : ℝ :=
  if ((s.1 u : unitInterval) : ℝ) ≤ I.lam u then 1 else 0

/-- The service indicator of link `(u, k)` read from one seed. -/
noncomputable def rS (I : Instance U K) (u : Fin U) (k : Fin K) (s : Seed U K) : ℝ :=
  if ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k then 1 else 0

theorem A_eq (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K) :
    (I.A u l ω : ℝ) = aS I u (ω.2 l) := by
  unfold Instance.A aS; split_ifs <;> simp

theorem R_eq (I : Instance U K) (u : Fin U) (k : Fin K) (l : ℕ) (ω : Ω U K) :
    (I.R u k l ω : ℝ) = rS I u k (ω.2 l) := by
  unfold Instance.R rS; split_ifs <;> simp

theorem meas_aS (I : Instance U K) (u : Fin U) : Measurable (aS I u) := by
  unfold aS
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_fst))
    measurable_const

theorem meas_rS (I : Instance U K) (u : Fin U) (k : Fin K) : Measurable (rS I u k) := by
  unfold rS
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_subtype_coe.comp
    ((measurable_pi_apply (u, k)).comp (measurable_fst.comp measurable_snd))) measurable_const

theorem volume_le (p : ℝ) (_h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (volume : Measure unitInterval) {y | (y : ℝ) ≤ p} = ENNReal.ofReal p := by
  rw [unitInterval.volume_apply]
  have : Subtype.val '' {y : unitInterval | (y : ℝ) ≤ p} = Set.Icc 0 p := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
    · rintro ⟨hx0, hxp⟩; exact ⟨⟨x, hx0, hxp.trans h1⟩, hxp, rfl⟩
  rw [this, Real.volume_Icc, sub_zero]

theorem pi_coord {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (S : Set unitInterval) :
    (Measure.pi fun _ : ι => (volume : Measure unitInterval)) {x | x i ∈ S} = volume S := by
  have : {x : ι → unitInterval | x i ∈ S} =
      Set.pi Set.univ (fun j => if j = i then S else Set.univ) := by
    ext x; simp
  rw [this, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem seed_arrival_prob [NeZero K] (I : Instance U K) (u : Fin U) :
    seedLaw U K {s | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u} = ENNReal.ofReal (I.lam u) := by
  classical
  have : {s : Seed U K | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u} =
      {x : Fin U → unitInterval | x u ∈ {y : unitInterval | (y : ℝ) ≤ I.lam u}} ×ˢ Set.univ := by
    ext s; simp
  rw [this, seedLaw, Measure.prod_prod, measure_univ, mul_one, pi_coord,
    volume_le _ (I.lam_nonneg u) (I.lam_le_one u)]

theorem seed_service_prob [NeZero K] (I : Instance U K) (u : Fin U) (k : Fin K) :
    seedLaw U K {s | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k} =
      ENNReal.ofReal (I.mu u k) := by
  classical
  have : {s : Seed U K | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k} =
      Set.univ ×ˢ ({x : Fin U × Fin K → unitInterval |
        x (u, k) ∈ {y : unitInterval | (y : ℝ) ≤ I.mu u k}} ×ˢ Set.univ) := by
    ext s; simp
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul,
    mul_one, pi_coord, volume_le _ (I.mu_nonneg u k) (I.mu_le_one u k)]

theorem integral_aS [NeZero K] (I : Instance U K) (u : Fin U) :
    ∫ s, aS I u s ∂(seedLaw U K) = I.lam u := by
  have hm : MeasurableSet {s : Seed U K | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u} :=
    measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_fst))
      measurable_const
  have : aS I u = {s : Seed U K | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u}.indicator 1 := by
    funext s; unfold aS; split_ifs with h
    · rw [Set.indicator_of_mem (show s ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show s ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_arrival_prob,
    ENNReal.toReal_ofReal (I.lam_nonneg u)]

theorem integral_rS [NeZero K] (I : Instance U K) (u : Fin U) (k : Fin K) :
    ∫ s, rS I u k s ∂(seedLaw U K) = I.mu u k := by
  have hm : MeasurableSet {s : Seed U K | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k} :=
    measurableSet_le (measurable_subtype_coe.comp
      ((measurable_pi_apply (u, k)).comp (measurable_fst.comp measurable_snd))) measurable_const
  have : rS I u k = {s : Seed U K | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k}.indicator 1 := by
    funext s; unfold rS; split_ifs with h
    · rw [Set.indicator_of_mem (show s ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show s ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_service_prob,
    ENNReal.toReal_ofReal (I.mu_nonneg u k)]

theorem aS_mem (I : Instance U K) (u : Fin U) (s : Seed U K) : aS I u s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold aS; split_ifs <;> simp

theorem rS_mem (I : Instance U K) (u : Fin U) (k : Fin K) (s : Seed U K) :
    rS I u k s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rS; split_ifs <;> simp

/-! ### Hoeffding for a function of one seed, summed over a finite set of slots -/

theorem integral_coord [NeZero K] (g : Seed U K → ℝ) (hg : Measurable g) (l : ℕ) :
    ∫ x, g (x l) ∂(μs U K) = ∫ s, g s ∂(seedLaw U K) := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw U K) l)
  rw [← h.map_eq, integral_map (measurable_pi_apply l).aemeasurable hg.aestronglyMeasurable]

/-- Hoeffding's inequality for `∑_{l ∈ S} g(seed l)` with `g` valued in `[a, a + 2]`. -/
theorem hoeffding_seed [NeZero K] (g : Seed U K → ℝ) (hg : Measurable g) (a : ℝ)
    (hga : ∀ s, g s ∈ Set.Icc a (a + 2)) (S : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (μs U K).real {y | x ≤ ∑ l ∈ S, (g (y l) - ∫ s, g s ∂(seedLaw U K))} ≤
      Real.exp (-x ^ 2 / (2 * S.card)) := by
  set m := ∫ s, g s ∂(seedLaw U K)
  have hind : iIndepFun (fun (l : ℕ) (y : ℕ → Seed U K) => (fun s => g s - m) (y l)) (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun _ s => g s - m)
      (fun _ => hg.sub_const m)
  have hsub : ∀ l ∈ S, HasSubgaussianMGF (fun y : ℕ → Seed U K => g (y l) - m) 1 (μs U K) := by
    intro l _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μs U K) (X := fun y => g (y l)) (a := a)
      (b := a + 2) (hg.comp (measurable_pi_apply l)).aemeasurable
      (Filter.Eventually.of_forall fun y => hga (y l))
    rw [integral_coord g hg l] at h
    have hc : ((‖a + 2 - a‖₊ / 2) ^ 2 : NNReal) = 1 := by
      have : a + 2 - a = 2 := by ring
      rw [this]
      ext
      simp
    rw [hc] at h
    exact h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => 1) (s := S) hsub hx
  simpa using h

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem exploreProb_nonneg (K l : ℕ) : 0 ≤ exploreProb K l :=
  le_min zero_le_one (by positivity)

theorem exploreProb_le_one (K l : ℕ) : exploreProb K l ≤ 1 := min_le_left _ _

/-- The explore indicator of slot `l` read from one seed. -/
noncomputable def eS (U K : ℕ) (l : ℕ) (z : Seed U K) : ℝ :=
  if ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l then 1 else 0

theorem explore_eq (l : ℕ) (ω : Ω U K) : (explore l ω : ℝ) = eS U K l (ω.2 l) := by
  unfold explore eS; split_ifs <;> simp

theorem meas_eS (l : ℕ) : Measurable (eS U K l) := by
  unfold eS
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (measurable_subtype_coe.comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const

theorem eS_mem (l : ℕ) (z : Seed U K) : eS U K l z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold eS; split_ifs <;> simp

theorem volume_lt (p : ℝ) (_h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (volume : Measure unitInterval) {y | (y : ℝ) < p} = ENNReal.ofReal p := by
  rw [unitInterval.volume_apply]
  have : Subtype.val '' {y : unitInterval | (y : ℝ) < p} = Set.Ico 0 p := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
    · rintro ⟨hx0, hxp⟩; exact ⟨⟨x, hx0, hxp.le.trans h1⟩, hxp, rfl⟩
  rw [this, Real.volume_Ico, sub_zero]

theorem seed_explore_prob [NeZero K] (l : ℕ) :
    seedLaw U K {z | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l} =
      ENNReal.ofReal (exploreProb K l) := by
  have : {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l} =
      Set.univ ×ˢ (Set.univ ×ˢ ({y : unitInterval | (y : ℝ) < exploreProb K l} ×ˢ Set.univ)) := by
    ext z; simp
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, measure_univ, one_mul, one_mul, mul_one,
    volume_lt _ (exploreProb_nonneg K l) (exploreProb_le_one K l)]

theorem integral_eS [NeZero K] (l : ℕ) :
    ∫ z, eS U K l z ∂(seedLaw U K) = exploreProb K l := by
  have hm : MeasurableSet {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l} :=
    measurableSet_lt (measurable_subtype_coe.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const
  have : eS U K l = {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l}.indicator 1 := by
    funext z; unfold eS; split_ifs with h
    · rw [Set.indicator_of_mem (show z ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show z ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_explore_prob,
    ENNReal.toReal_ofReal (exploreProb_nonneg K l)]

theorem mgf_eS [NeZero K] (l : ℕ) (θ : ℝ) :
    mgf (fun y : ℕ → Seed U K => eS U K l (y l)) (μs U K) θ ≤
      Real.exp ((Real.exp θ - 1) * exploreProb K l) := by
  have hpt : ∀ z : Seed U K, Real.exp (θ * eS U K l z) = 1 + (Real.exp θ - 1) * eS U K l z := by
    intro z; unfold eS; split_ifs <;> simp
  have hint : Integrable (eS U K l) (seedLaw U K) :=
    Integrable.of_mem_Icc 0 1 (meas_eS l).aemeasurable (Filter.Eventually.of_forall (eS_mem l))
  have h1 : mgf (fun y : ℕ → Seed U K => eS U K l (y l)) (μs U K) θ =
      1 + (Real.exp θ - 1) * exploreProb K l := by
    unfold mgf
    rw [integral_coord (fun z => Real.exp (θ * eS U K l z))
      (Real.measurable_exp.comp ((meas_eS l).const_mul θ)) l]
    simp_rw [hpt]
    rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, integral_eS]
    simp
  rw [h1]
  linarith [Real.add_one_le_exp ((Real.exp θ - 1) * exploreProb K l)]

/-- Chernoff bound for the number of explore slots in a finite set of slots, under the seed law. -/
theorem chernoff_explore_seed [NeZero K] (S : Finset ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    (μs U K).real {y | a ≤ ∑ l ∈ S, eS U K l (y l)} ≤
      Real.exp (-θ * a + (Real.exp θ - 1) * ∑ l ∈ S, exploreProb K l) := by
  set X : ℕ → (ℕ → Seed U K) → ℝ := fun l y => eS U K l (y l) with hX
  have hind : iIndepFun X (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun l => eS U K l)
      (fun l => meas_eS l)
  have hmeas : ∀ l, Measurable (X l) := fun l => (meas_eS l).comp (measurable_pi_apply l)
  have hsum : {y | a ≤ ∑ l ∈ S, eS U K l (y l)} = {y | a ≤ (∑ l ∈ S, X l) y} := by
    ext y; simp [hX, Finset.sum_apply]
  have hbdd : ∀ y, (∑ l ∈ S, X l) y ∈ Set.Icc (0 : ℝ) S.card := by
    intro y
    rw [Finset.sum_apply]
    constructor
    · exact Finset.sum_nonneg fun l _ => (eS_mem l (y l)).1
    · calc ∑ l ∈ S, X l y ≤ ∑ _l ∈ S, (1 : ℝ) := Finset.sum_le_sum fun l _ => (eS_mem l (y l)).2
        _ = S.card := by simp
  have hint : Integrable (fun y => Real.exp (θ * (∑ l ∈ S, X l) y)) (μs U K) := by
    refine Integrable.of_mem_Icc 0 (Real.exp (θ * S.card)) ?_ (Filter.Eventually.of_forall ?_)
    · have hm : Measurable (∑ l ∈ S, X l) := by
        rw [show (∑ l ∈ S, X l) = fun y => ∑ l ∈ S, X l y from by
          funext y; simp [Finset.sum_apply]]
        exact Finset.measurable_fun_sum S fun l _ => hmeas l
      exact (Real.measurable_exp.comp (hm.const_mul θ)).aemeasurable
    · intro y
      refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
      exact mul_le_mul_of_nonneg_left (hbdd y).2 hθ
  have hch := measure_ge_le_exp_mul_mgf (μ := μs U K) (X := ∑ l ∈ S, X l) a hθ hint
  rw [hind.mgf_sum hmeas S] at hch
  have hprod : ∏ l ∈ S, mgf (X l) (μs U K) θ ≤
      ∏ l ∈ S, Real.exp ((Real.exp θ - 1) * exploreProb K l) :=
    Finset.prod_le_prod (fun l _ => mgf_nonneg) (fun l _ => mgf_eS l θ)
  rw [← Real.exp_sum] at hprod
  rw [hsum]
  calc (μs U K).real {y | a ≤ (∑ l ∈ S, X l) y}
      ≤ Real.exp (-θ * a) * ∏ l ∈ S, mgf (X l) (μs U K) θ := hch
    _ ≤ Real.exp (-θ * a) * Real.exp (∑ l ∈ S, (Real.exp θ - 1) * exploreProb K l) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-θ * a + (Real.exp θ - 1) * ∑ l ∈ S, exploreProb K l) := by
        rw [← Real.exp_add, Finset.mul_sum]

/-- Chernoff bound for explore counts under `I.P`. -/
theorem chernoff_explore [NeZero K] (I : Instance U K) (S : Finset ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    I.P.real {ω : Ω U K | a ≤ ((∑ l ∈ S, explore l ω : ℕ) : ℝ)} ≤
      Real.exp (-θ * a + (Real.exp θ - 1) * ∑ l ∈ S, exploreProb K l) := by
  have hset : {ω : Ω U K | a ≤ ((∑ l ∈ S, explore l ω : ℕ) : ℝ)} =
      {ω : Ω U K | ω.2 ∈ {y | a ≤ ∑ l ∈ S, eS U K l (y l)}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.cast_sum, explore_eq]
  rw [hset]
  exact (P_real_le_seed I _).trans (chernoff_explore_seed S a θ hθ)

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

theorem log_two_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9

theorem log_two_lt : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)

theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact (Real.exp_one_lt_d9.trans (by norm_num)).le

theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

theorem exp_three_halves_le : Real.exp (3 / 2) ≤ 4.5 := by
  have h : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp 1 ^ 3 < 20.25 := by
    have := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
      _ < 20.25 := by norm_num
  nlinarith [Real.exp_pos (3 / 2)]

/-- `log l − log (l − 1) ≥ 1 / l` for `l ≥ 2`. -/
theorem log_sub_log_pred (l : ℕ) (hl : 2 ≤ l) :
    1 / (l : ℝ) ≤ Real.log l - Real.log ((l - 1 : ℕ) : ℝ) := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hc : (((l - 1 : ℕ)) : ℝ) = l - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hc]
  have h := Real.log_le_sub_one_of_pos (x := ((l : ℝ) - 1) / l) (div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at h
  have : ((l : ℝ) - 1) / l - 1 = -(1 / l) := by field_simp; ring
  linarith

/-- The per-slot bound `min{1, 3K log² l / l} ≤ K (log³ l − log³ (l − 1))` for `l ≥ 3`. -/
theorem exploreProb_le_diff (K : ℕ) (hK : 2 ≤ K) (l : ℕ) (hl : 3 ≤ l) :
    exploreProb K l ≤ K * (Real.log l ^ 3 - Real.log ((l - 1 : ℕ) : ℝ) ^ 3) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hlpos : (0 : ℝ) < l := by linarith
  set a := Real.log ((l - 1 : ℕ) : ℝ) with ha
  set b := Real.log l with hb
  have hdiff := log_sub_log_pred l (by omega)
  rw [← ha, ← hb] at hdiff
  have ha0 : Real.log 2 ≤ a := by
    rw [ha]; apply Real.log_le_log (by norm_num)
    have : 2 ≤ l - 1 := by omega
    exact_mod_cast this
  have hab : a ≤ b := by
    rw [ha, hb]; apply Real.log_le_log
    · have : 2 ≤ l - 1 := by omega
      have : (2 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    · exact_mod_cast Nat.sub_le l 1
  have hl2 := log_two_gt
  have hcube : b ^ 3 - a ^ 3 = (b - a) * (a ^ 2 + a * b + b ^ 2) := by ring
  by_cases hl8 : l ≤ 8
  · -- small `l`: `exploreProb ≤ 1 ≤ 2 (b³ − a³)`
    have hq : (l : ℝ) / 2 ≤ a ^ 2 + a * b + b ^ 2 := by
      by_cases hl4 : l ≤ 4
      · have hb3 : 1 ≤ b := by
          rw [hb]; refine le_trans one_le_log_three (Real.log_le_log (by norm_num) hl')
        have : (l : ℝ) ≤ 4 := by exact_mod_cast hl4
        nlinarith
      · have ha4 : 2 * Real.log 2 ≤ a := by
          rw [ha, ← Real.log_rpow (by norm_num)]
          apply Real.log_le_log (by norm_num)
          have : 4 ≤ l - 1 := by omega
          have : (4 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast this
          norm_num; linarith
        have : (l : ℝ) ≤ 8 := by exact_mod_cast hl8
        nlinarith
    have hd : (1 : ℝ) / 2 ≤ b ^ 3 - a ^ 3 := by
      rw [hcube]
      have hq0 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith
      calc (1 : ℝ) / 2 = (1 / l) * (l / 2) := by field_simp
        _ ≤ (b - a) * (a ^ 2 + a * b + b ^ 2) := by
          apply mul_le_mul hdiff hq (by positivity) (by linarith [hdiff, div_pos one_pos hlpos])
    calc exploreProb K l ≤ 1 := exploreProb_le_one K l
      _ ≤ 2 * (b ^ 3 - a ^ 3) := by linarith
      _ ≤ K * (b ^ 3 - a ^ 3) := by
          apply mul_le_mul_of_nonneg_right hKr; linarith
  · -- large `l`: mean value theorem and antitonicity of `log x / √x` on `[e², ∞)`
    push Not at hl8
    have hl9 : (9 : ℝ) ≤ l := by exact_mod_cast hl8
    have hc : (((l - 1 : ℕ)) : ℝ) = l - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => Real.log x ^ 3)
      (fun x => 3 * Real.log x ^ 2 * (1 / x)) (show (l : ℝ) - 1 < l by linarith)
      (by
        apply ContinuousOn.pow
        apply Real.continuousOn_log.mono
        intro x hx; simp only [Set.mem_Icc] at hx; simp only [Set.mem_compl_iff,
          Set.mem_singleton_iff]; linarith [hx.1])
      (by
        intro x hx
        simp only [Set.mem_Ioo] at hx
        have hx0 : x ≠ 0 := by linarith
        have h1 := (hasDerivAt_pow 3 (Real.log x)).comp x (Real.hasDerivAt_log hx0)
        have h2 : (3 : ℝ) * Real.log x ^ 2 * (1 / x) =
            ((3 : ℕ) : ℝ) * Real.log x ^ (3 - 1) * x⁻¹ := by norm_num
        rw [h2]; exact h1)
    simp only [Set.mem_Ioo] at hc1
    have hcpos : 0 < c := by linarith
    have hslope : Real.log l ^ 3 - Real.log ((l : ℝ) - 1) ^ 3 = 3 * Real.log c ^ 2 * (1 / c) := by
      rw [hc2]; field_simp; ring
    -- `log c / √c ≥ log l / √l`
    have he : Real.exp 2 ≤ c := by linarith [exp_two_le_eight]
    have hmono := Real.log_div_sqrt_antitoneOn (Set.mem_Ici.mpr he)
      (Set.mem_Ici.mpr (he.trans hc1.2.le)) hc1.2.le
    simp only at hmono
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
    have hlogl : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
    have hsq : Real.log l ^ 2 / l ≤ Real.log c ^ 2 / c := by
      have h1 : (Real.log l / √(l : ℝ)) ^ 2 ≤ (Real.log c / √c) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hmono
      rwa [div_pow, div_pow, Real.sq_sqrt hcpos.le, Real.sq_sqrt hlpos.le] at h1
    calc exploreProb K l ≤ 3 * K * Real.log l ^ 2 / l := min_le_right _ _
      _ = K * (3 * (Real.log l ^ 2 / l)) := by ring
      _ ≤ K * (3 * (Real.log c ^ 2 / c)) := by gcongr
      _ = K * (b ^ 3 - a ^ 3) := by
          rw [ha, hb, hc, hslope]; ring

/-- Telescoping. -/
theorem sum_Ioc_le_telescope (g G : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ l, a < l → l ≤ b → g l ≤ G l - G (l - 1)) :
    ∑ l ∈ Finset.Ioc a b, g l ≤ G b - G a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have h1 := ih (fun l hl1 hl2 => h l hl1 (by omega))
    have h2 := h (n + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at h2
    linarith

/-- `∑_{l ∈ (t₁, t₂]} min{1, 3K log² l / l} ≤ K (log³ t₂ − log³ t₁)` whenever `t₁ ≥ 2`. -/
theorem sum_exploreProb_le (K : ℕ) (hK : 2 ≤ K) (t₁ t₂ : ℕ) (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    ∑ l ∈ Finset.Ioc t₁ t₂, exploreProb K l ≤
      K * (Real.log t₂ ^ 3 - Real.log t₁ ^ 3) := by
  have := sum_Ioc_le_telescope (fun l => exploreProb K l)
    (fun l => K * Real.log (l : ℝ) ^ 3) t₁ t₂ h₁₂ (fun l hl1 _ => by
      have := exploreProb_le_diff K hK l (by omega)

      linarith)
  beta_reduce at this
  linarith

/-- The same bound for `t₁ = 1 < 3 ≤ t₂`. -/
theorem sum_exploreProb_le_one (K : ℕ) (hK : 2 ≤ K) (t₂ : ℕ) (h₂ : 3 ≤ t₂) :
    ∑ l ∈ Finset.Ioc 1 t₂, exploreProb K l ≤
      K * (Real.log t₂ ^ 3 - Real.log (1 : ℕ) ^ 3) := by
  have hsplit : Finset.Ioc 1 t₂ = insert 2 (insert 3 (Finset.Ioc 3 t₂)) := by
    ext l; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h3 := sum_exploreProb_le K hK 3 t₂ (by norm_num) h₂
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog3 := one_le_log_three
  have : (2 : ℝ) ≤ K * Real.log ((3 : ℕ) : ℝ) ^ 3 := by
    push_cast
    nlinarith [pow_le_pow_left₀ (by norm_num) hlog3 3]
  have e2 := exploreProb_le_one K 2
  have e3 := exploreProb_le_one K 3
  simp only [Nat.cast_one, Real.log_one] at *
  push_cast at *
  nlinarith

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

theorem exp_quarter_le : Real.exp (1 / 4) ≤ 1.285 := by
  by_contra h
  push Not at h
  have h4 : (1.285 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h4
  norm_num at h4
  have := Real.exp_one_lt_d9
  linarith

theorem exp_s0_ge : (738 : ℝ) ≤ Real.exp ((2.57 : ℝ) ^ 2) := by
  have h1 : Real.exp ((2.57 : ℝ) ^ 2) = Real.exp 1 ^ 6 * Real.exp 0.6049 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.6049 by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  rw [h1]
  have h6 : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he.le 6
  calc (738 : ℝ) ≤ (2.7182818283 : ℝ) ^ 6 * 1.8303 := by norm_num
    _ ≤ Real.exp 1 ^ 6 * Real.exp 0.6049 :=
        mul_le_mul h6 (by linarith) (by norm_num) (by positivity)

theorem log5800_ge : (8.49 : ℝ) ≤ Real.log 5800 := by
  have h1 : Real.exp 8.49 = Real.exp 1 ^ 8 * Real.exp 0.49 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have h2 := Real.abs_exp_sub_one_sub_id_le (show |(0.49 : ℝ)| ≤ 1 by norm_num)
  have h2' : Real.exp 0.49 ≤ 1 + 0.49 + 0.49 ^ 2 := by
    have := (abs_le.mp h2).2; linarith
  have h8 : Real.exp 1 ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he.le 8
  have hexp : Real.exp 8.49 ≤ 5800 := by
    rw [h1]
    calc Real.exp 1 ^ 8 * Real.exp 0.49 ≤ (2.7182818286 : ℝ) ^ 8 * (1 + 0.49 + 0.49 ^ 2) :=
          mul_le_mul h8 h2' (Real.exp_pos _).le (by positivity)
      _ ≤ 5800 := by norm_num
  calc (8.49 : ℝ) = Real.log (Real.exp 8.49) := (Real.log_exp _).symm
    _ ≤ Real.log 5800 := Real.log_le_log (Real.exp_pos _) hexp

theorem exp_ge_poly7 (s : ℝ) (hs : 2.57 ≤ s) : 0.64125 * s ^ 7 + 6 * s ≤ Real.exp (s ^ 2) := by
  set ρ := s / 2.57 with hρdef
  have hρ : 1 ≤ ρ := by rw [hρdef, le_div_iff₀ (by norm_num)]; linarith
  have hsρ : s = 2.57 * ρ := by rw [hρdef]; field_simp
  have hx0 : 0 ≤ (s ^ 2 - 2.57 ^ 2) / 7 := by
    apply div_nonneg _ (by norm_num); nlinarith
  have h1 : (1 + (s ^ 2 - 2.57 ^ 2) / 7) ^ 7 ≤ Real.exp (s ^ 2 - 2.57 ^ 2) := by
    have := Real.add_one_le_exp ((s ^ 2 - 2.57 ^ 2) / 7)
    calc (1 + (s ^ 2 - 2.57 ^ 2) / 7) ^ 7 ≤ Real.exp ((s ^ 2 - 2.57 ^ 2) / 7) ^ 7 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 7
      _ = Real.exp (s ^ 2 - 2.57 ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : ρ ≤ 1 + (s ^ 2 - 2.57 ^ 2) / 7 := by
    rw [hsρ]
    have : 0 ≤ (ρ - 1) * (2.57 ^ 2 * (ρ + 1) - 7) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have h3 : ρ ^ 7 ≤ Real.exp (s ^ 2 - 2.57 ^ 2) :=
    (pow_le_pow_left₀ (by linarith) h2 7).trans h1
  have hρ7 : ρ ≤ ρ ^ 7 := by
    calc ρ = ρ ^ 1 := (pow_one ρ).symm
      _ ≤ ρ ^ 7 := pow_le_pow_right₀ hρ (by norm_num)
  have h4 : 0.64125 * s ^ 7 + 6 * s ≤ (0.64125 * 2.57 ^ 7 + 6 * 2.57) * ρ ^ 7 := by
    rw [hsρ]
    have : 0.64125 * (2.57 * ρ) ^ 7 = 0.64125 * 2.57 ^ 7 * ρ ^ 7 := by ring
    nlinarith
  have h5 : (0.64125 * 2.57 ^ 7 + 6 * 2.57 : ℝ) ≤ Real.exp (2.57 ^ 2) := by
    have := exp_s0_ge; norm_num at this ⊢; linarith
  calc 0.64125 * s ^ 7 + 6 * s ≤ (0.64125 * 2.57 ^ 7 + 6 * 2.57) * ρ ^ 7 := h4
    _ ≤ Real.exp (2.57 ^ 2) * Real.exp (s ^ 2 - 2.57 ^ 2) :=
        mul_le_mul h5 h3 (by positivity) (by positivity)
    _ = Real.exp (s ^ 2) := by rw [← Real.exp_add]; ring_nf

theorem exp_ge_poly9 (s : ℝ) (hs : 2.57 ≤ s) : 0.1425 * s ^ 9 + 4 * s ^ 3 - 57 ≤ Real.exp (s ^ 2) := by
  set G : ℝ → ℝ := fun x => Real.exp (x ^ 2) - 0.1425 * x ^ 9 - 4 * x ^ 3 with hG
  set G' : ℝ → ℝ := fun x => Real.exp (x ^ 2) * (2 * x) - 0.1425 * (9 * x ^ 8) - 4 * (3 * x ^ 2)
    with hG'
  have hd : ∀ x, HasDerivAt G (G' x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).exp
      convert this using 1; ring
    have h2 := (hasDerivAt_pow 9 x).const_mul (0.1425 : ℝ)
    have h3 := (hasDerivAt_pow 3 x).const_mul (4 : ℝ)
    have := (h1.sub h2).sub h3
    have hfun : (((fun x : ℝ => Real.exp (x ^ 2)) - fun y => 0.1425 * y ^ 9) -
        fun y => 4 * y ^ 3) = G := by
      funext y; simp only [Pi.sub_apply, hG]
    rw [hfun] at this
    refine this.congr_deriv ?_
    simp only [hG']; push_cast; ring
  have hG0 : -57 ≤ G 2.57 := by
    simp only [hG]
    have := exp_s0_ge
    norm_num at this ⊢; linarith
  have hmono : G 2.57 ≤ G s := by
    rcases eq_or_lt_of_le hs with heq | hlt
    · rw [heq]
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope G G' hlt
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    have hc1 : 2.57 ≤ c := hc.1.le
    have hc0 : 0 < c := by linarith
    have hpos : 0 ≤ G' c := by
      simp only [hG']
      have := exp_ge_poly7 c hc1
      have : 0 ≤ 2 * c * (Real.exp (c ^ 2) - (0.64125 * c ^ 7 + 6 * c)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have : G s - G 2.57 = G' c * (s - 2.57) := by
      rw [hcd]; field_simp
    nlinarith
  have : G s = Real.exp (s ^ 2) - 0.1425 * s ^ 9 - 4 * s ^ 3 := rfl
  linarith

end QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB QueueBandit.QUCB.SeedAux in
theorem solution {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (β : ℝ) (hβ : 1 < β) (t : ℕ) (ht : 5800 ≤ t)
    (hw : (2 * Real.log t) ^ ((2 : ℝ) / 3) ≤ Real.log (w β t)) :
    I.P.real {ω : Ω U K | (K : ℝ) * w β t < ((∑ l ∈ Finset.Icc 1 t, explore l ω : ℕ) : ℝ)} ≤
      ((t : ℝ) ^ (2 * K))⁻¹ := by
  have : NeZero K := ⟨by omega⟩
  have htR : (5800 : ℝ) ≤ t := by exact_mod_cast ht
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set L := Real.log (t : ℝ) with hLdef
  have hL : 8.49 ≤ L := log5800_ge.trans (Real.log_le_log (by norm_num) htR)
  have hwpos : 0 < w β t := Real.rpow_pos_of_pos (by linarith) _
  have h2L : 0 ≤ 2 * L := by linarith
  set s := (2 * L) ^ ((1 : ℝ) / 3) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg h2L _
  have hs3 : s ^ 3 = 2 * L := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul h2L]; norm_num
  have hs2 : s ^ 2 = (2 * L) ^ ((2 : ℝ) / 3) := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul h2L]; norm_num
  have hs : 2.57 ≤ s := by
    by_contra h
    push Not at h
    have : s ^ 3 < 2.57 ^ 3 := pow_lt_pow_left₀ h hs0 (by norm_num)
    rw [hs3] at this; norm_num at this; linarith
  have hexpw : Real.exp (s ^ 2) ≤ w β t := by
    rw [hs2]
    calc Real.exp ((2 * L) ^ ((2 : ℝ) / 3)) ≤ Real.exp (Real.log (w β t)) := Real.exp_le_exp.mpr hw
      _ = w β t := Real.exp_log hwpos
  have hwbig := (exp_ge_poly9 s hs).trans hexpw
  have hs9 : s ^ 9 = 8 * L ^ 3 := by
    have : s ^ 9 = (s ^ 3) ^ 3 := by ring
    rw [this, hs3]; ring
  have hw' : 1.14 * L ^ 3 + 8 * L - 57 ≤ w β t := by
    rw [hs9, hs3] at hwbig; linarith
  -- the mean number of explore slots
  have hμ : ∑ l ∈ Finset.Icc 1 t, exploreProb K l ≤ K * (L ^ 3 - 50) := by
    have hsplit : Finset.Icc 1 t = Finset.Ioc 0 128 ∪ Finset.Ioc 128 t := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Ioc 0 128) (Finset.Ioc 128 t) := by
      rw [Finset.disjoint_left]; intro l h1 h2
      simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hA : ∑ l ∈ Finset.Ioc 0 128, exploreProb K l ≤ 128 := by
      calc ∑ l ∈ Finset.Ioc 0 128, exploreProb K l ≤ ∑ l ∈ Finset.Ioc 0 128, (1 : ℝ) :=
            Finset.sum_le_sum fun l _ => exploreProb_le_one K l
        _ = 128 := by simp
    have hB := sum_exploreProb_le K hK 128 t (by norm_num) (by omega)
    have hlog128 : (4.85 : ℝ) ≤ Real.log ((128 : ℕ) : ℝ) := by
      rw [show ((128 : ℕ) : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9; push_cast; linarith
    have hc : (114 : ℝ) ≤ Real.log ((128 : ℕ) : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hlog128 3
      norm_num at this ⊢; linarith
    have hKc : (128 : ℝ) ≤ K * (Real.log ((128 : ℕ) : ℝ) ^ 3 - 50) := by nlinarith
    have : (K : ℝ) * (Real.log (t : ℝ) ^ 3 - Real.log ((128 : ℕ) : ℝ) ^ 3) + 128 ≤
        K * (L ^ 3 - 50) := by
      rw [← hLdef]; nlinarith
    linarith
  have hμ0 : 0 ≤ ∑ l ∈ Finset.Icc 1 t, exploreProb K l :=
    Finset.sum_nonneg fun l _ => exploreProb_nonneg K l
  have hsub : {ω : Ω U K | (K : ℝ) * w β t < ((∑ l ∈ Finset.Icc 1 t, explore l ω : ℕ) : ℝ)} ⊆
      {ω : Ω U K | (K : ℝ) * w β t ≤ ((∑ l ∈ Finset.Icc 1 t, explore l ω : ℕ) : ℝ)} :=
    by intro ω h; simp only [Set.mem_ofPred_eq] at h ⊢; exact h.le
  refine (measureReal_mono hsub).trans
    ((chernoff_explore I (Finset.Icc 1 t) ((K : ℝ) * w β t) (1 / 4) (by norm_num)).trans ?_)
  have he := exp_quarter_le
  have he0 : 0 ≤ Real.exp (1 / 4) - 1 := by
    have := Real.add_one_le_exp (1 / 4 : ℝ); linarith
  have e1 : (Real.exp (1 / 4) - 1) * ∑ l ∈ Finset.Icc 1 t, exploreProb K l ≤
      0.285 * (K * (L ^ 3 - 50)) := by
    calc (Real.exp (1 / 4) - 1) * ∑ l ∈ Finset.Icc 1 t, exploreProb K l
        ≤ 0.285 * ∑ l ∈ Finset.Icc 1 t, exploreProb K l :=
          mul_le_mul_of_nonneg_right (by linarith) hμ0
      _ ≤ 0.285 * (K * (L ^ 3 - 50)) := mul_le_mul_of_nonneg_left hμ (by norm_num)
  have e2 : (K : ℝ) * (1.14 * L ^ 3 + 8 * L - 57) ≤ K * w β t := mul_le_mul_of_nonneg_left hw' hK0
  have hexp : -(1 / 4) * ((K : ℝ) * w β t) + (Real.exp (1 / 4) - 1) *
      ∑ l ∈ Finset.Icc 1 t, exploreProb K l ≤ -((2 * K : ℕ) * L) := by
    push_cast; linarith
  refine le_trans (Real.exp_le_exp.mpr hexp) (le_of_eq ?_)
  have htpos : (0 : ℝ) < t := by linarith
  rw [Real.exp_neg, hLdef, ← Real.log_pow, Real.exp_log (by positivity)]

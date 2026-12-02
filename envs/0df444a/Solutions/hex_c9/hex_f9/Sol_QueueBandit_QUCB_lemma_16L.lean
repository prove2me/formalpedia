-- Prove2me | solution 1 for QueueBandit.QUCB.lemma_16L
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:12:59.492191+00:00
-- url     : https://prove2.me/submissions/5cca9588-2680-422d-b041-761676ac2d2d

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1
import Definitions.hex_4a.hex_25.Def_QueueBandit_QUCB_E1late
import Theorems.hex_0a.hex_98.Thm_QueueBandit_QUCB_lemma_12
import Theorems.hex_da.hex_81.Thm_QueueBandit_QUCB_lemma_14L
import Theorems.hex_7b.hex_08.Thm_QueueBandit_QUCB_lemma_15
import Theorems.hex_ee.hex_9c.Thm_QueueBandit_QUCB_lemma_10_a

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

theorem eps_pos' (I : Instance U K) (u : Fin U) : 0 < I.eps u := by
  have := I.stable u; unfold Instance.eps Instance.muStar; linarith

theorem eps_le_one' (I : Instance U K) (u : Fin U) : I.eps u ≤ 1 := by
  unfold Instance.eps Instance.muStar; linarith [I.mu_le_one u (I.kstar u), I.lam_nonneg u]

/-- Hoeffding for `∑_{l ∈ S} (A_u(l) − R_{u k*_u}(l))` (mean `−ε_u` per slot). -/
theorem hoeff_AR [NeZero K] (I : Instance U K) (u : Fin U) (S : Finset ℕ) (c : ℝ)
    (hc : 0 ≤ c + I.eps u * S.card) :
    I.P.real {ω : Ω U K | c ≤ ∑ l ∈ S, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ))} ≤
      Real.exp (-(c + I.eps u * S.card) ^ 2 / (2 * S.card)) := by
  set g : Seed U K → ℝ := fun z => aS I u z - rS I u (I.kstar u) z with hg
  have hgm : Measurable g := (meas_aS I u).sub (meas_rS I u _)
  have hgI : ∫ z, g z ∂(seedLaw U K) = -I.eps u := by
    rw [hg, integral_sub, integral_aS, integral_rS]
    · unfold Instance.eps Instance.muStar; ring
    · exact Integrable.of_mem_Icc 0 1 (meas_aS I u).aemeasurable
        (Filter.Eventually.of_forall (aS_mem I u))
    · exact Integrable.of_mem_Icc 0 1 (meas_rS I u _).aemeasurable
        (Filter.Eventually.of_forall (rS_mem I u _))
  have hga : ∀ z, g z ∈ Set.Icc (-1 : ℝ) (-1 + 2) := by
    intro z
    have h1 := aS_mem I u z
    have h2 := rS_mem I u (I.kstar u) z
    simp only [Set.mem_Icc] at h1 h2 ⊢
    constructor <;> simp only [hg] <;> linarith
  have hset : {ω : Ω U K | c ≤ ∑ l ∈ S, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ))} ⊆
      {ω : Ω U K | ω.2 ∈ {y | c + I.eps u * S.card ≤ ∑ l ∈ S,
        (g (y l) - ∫ z, g z ∂(seedLaw U K))}} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, A_eq, R_eq] at hω ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, hgI, nsmul_eq_mul]
    simp only [hg]
    linarith
  calc _ ≤ _ := measureReal_mono hset
    _ ≤ _ := P_real_le_seed I _
    _ ≤ _ := hoeffding_seed g hgm (-1) hga S hc

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open QueueBandit.QUCB

variable {U K : ℕ}

/-- One slot of `Q_u` while the queue stays positive. -/
theorem Q_step_le (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (j : ℕ) (ω : Ω U K)
    (hQ : A.Q I u (j + 1) ω ≠ 0) :
    (A.Q I u (j + 1) ω : ℤ) ≤ (A.Q I u j ω : ℤ) +
      ((I.A u (j + 1) ω : ℤ) - (I.R u (I.kstar u) (j + 1) ω : ℤ)) +
      ((explore (j + 1) ω : ℤ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k (j + 1) ω : ℤ)) := by
  classical
  have hQd : A.Q I u (j + 1) ω = A.Q I u j ω + I.A u (j + 1) ω - A.S I u (j + 1) ω := rfl
  set κ := (A.kappa I (j + 1) ω).1 u with hκ
  have hS : A.S I u (j + 1) ω = I.R u κ (j + 1) ω := rfl
  have hr1 : I.R u (I.kstar u) (j + 1) ω ≤ 1 := by unfold Instance.R; split_ifs <;> simp
  have hsum_nn : (0 : ℤ) ≤ ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u),
      (A.exploit I u k (j + 1) ω : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hinc : (A.Q I u (j + 1) ω : ℤ) ≤ (A.Q I u j ω : ℤ) + (I.A u (j + 1) ω : ℤ) -
      (A.S I u (j + 1) ω : ℤ) := by
    rw [hQd] at hQ ⊢
    omega
  have he0 : (0 : ℤ) ≤ (explore (U := U) (K := K) (j + 1) ω : ℤ) := Nat.cast_nonneg _
  by_cases hk : κ = I.kstar u
  · rw [hS, hk] at hinc
    linarith
  · have hs0 : (0 : ℤ) ≤ (A.S I u (j + 1) ω : ℤ) := Nat.cast_nonneg _
    have hr1' : (I.R u (I.kstar u) (j + 1) ω : ℤ) ≤ 1 := by exact_mod_cast hr1
    by_cases he : explore (U := U) (K := K) (j + 1) ω = 0
    · have hex : A.exploit I u κ (j + 1) ω = 1 := by
        unfold QUCBRule.exploit
        rw [if_pos ⟨he, rfl⟩]
      have hmem : κ ∈ Finset.univ.filter (fun k => k ≠ I.kstar u) := by simp [hk]
      have hle : (A.exploit I u κ (j + 1) ω : ℤ) ≤ ∑ k ∈ Finset.univ.filter
          (fun k => k ≠ I.kstar u), (A.exploit I u k (j + 1) ω : ℤ) :=
        Finset.single_le_sum (f := fun k => (A.exploit I u k (j + 1) ω : ℤ))
          (fun _ _ => Nat.cast_nonneg _) hmem
      rw [hex] at hle
      push_cast at hle
      linarith
    · have he1 : explore (U := U) (K := K) (j + 1) ω = 1 := by
        have : explore (U := U) (K := K) (j + 1) ω ≤ 1 := by unfold explore; split_ifs <;> simp
        omega
      rw [he1]
      push_cast
      linarith

/-- Over a window on which the queue never empties. -/
theorem Q_window_le (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (a b : ℕ) (hab : a ≤ b)
    (ω : Ω U K) (hpos : ∀ l, a < l → l ≤ b → A.Q I u l ω ≠ 0) :
    (A.Q I u b ω : ℤ) ≤ (A.Q I u a ω : ℤ) +
      ∑ l ∈ Finset.Ioc a b, ((I.A u l ω : ℤ) - (I.R u (I.kstar u) l ω : ℤ)) +
      ∑ l ∈ Finset.Ioc a b, ((explore l ω : ℤ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℤ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
    have h1 := ih (fun l hl1 hl2 => hpos l hl1 (by omega))
    have h2 := Q_step_le A I u n ω (hpos (n + 1) (by omega) le_rfl)
    linarith

/-- The defining properties of `B_u(t)`. -/
theorem B_spec (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (t : ℕ) (ω : Ω U K) :
    A.B I u t ω ≤ t ∧ ∀ l, t - A.B I u t ω < l → l ≤ t → A.Q I u l ω ≠ 0 := by
  classical
  unfold QUCBRule.B
  split_ifs with h
  · have hs := Nat.find_spec h
    refine ⟨hs.1, ?_⟩
    intro l hl hlt hQ
    have hlt' : t - l < Nat.find h := by omega
    have := Nat.find_min h hlt'
    apply this
    refine ⟨by omega, ?_⟩
    rw [show t - (t - l) = l by omega]
    exact hQ
  · refine ⟨le_rfl, ?_⟩
    intro l _ hlt hQ
    exact h ⟨t - l, by omega, by rw [show t - (t - l) = l by omega]; exact hQ⟩

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- On `ℰ₁ ∩ ℰ₂`, explore plus sub-optimal exploit over a late window is at most `K w`. -/
theorem window_EI_le (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U) (t a b : ℕ)
    (ha : ⌊w β t⌋₊ ≤ a) (hb : b ≤ t) (ω : Ω U K) (h1 : ω ∈ A.E1 I β t)
    (h2 : ω ∈ E2 (U := U) (K := K) β t) :
    ∑ l ∈ Finset.Ioc a b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      K * w β t := by
  have hz : ∀ l ∈ Finset.Ioc a b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc ⌊w β t⌋₊ t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  have h2' := h2
  simp only [E2, Set.mem_ofPred_eq] at h2'
  refine le_trans ?_ h2'
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
  · intro _ _ _; positivity

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- On `ℰ₁`, explore plus sub-optimal exploit over a late sub-window `(c, b] ⊆ (a, b]` is at most
the explore count over `(a, b]`. -/
theorem window_EI_le_explore (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U)
    (t a c b : ℕ) (ha : ⌊w β t⌋₊ ≤ a) (hac : a ≤ c) (hb : b ≤ t) (ω : Ω U K)
    (h1 : ω ∈ A.E1 I β t) :
    ∑ l ∈ Finset.Ioc c b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      ((∑ l ∈ Finset.Ioc a b, explore l ω : ℕ) : ℝ) := by
  have hz : ∀ l ∈ Finset.Ioc c b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc ⌊w β t⌋₊ t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc] at hi ⊢; omega
  · intro _ _ _; positivity

/-- `log³ a − log³ c ≤ 3 log² a · (a − c)/c` for `1 ≤ c ≤ a`. -/
theorem log_cube_sub_le (a c : ℝ) (hc : 1 ≤ c) (hca : c ≤ a) :
    Real.log a ^ 3 - Real.log c ^ 3 ≤ 3 * Real.log a ^ 2 * ((a - c) / c) := by
  have hc0 : 0 < c := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hla : Real.log c ≤ Real.log a := Real.log_le_log hc0 hca
  have hd : Real.log a - Real.log c ≤ (a - c) / c := by
    rw [← Real.log_div (by linarith) hc0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < a / c from div_pos (by linarith) hc0)
    rw [sub_div, div_self hc0.ne'] ; linarith
  have hfac : Real.log a ^ 3 - Real.log c ^ 3 = (Real.log a - Real.log c) *
      (Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2) := by ring
  have hsq : Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2 ≤ 3 * Real.log a ^ 2 := by
    nlinarith
  have hsq0 : 0 ≤ Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2 := by
    have : 0 ≤ Real.log a * Real.log c := mul_nonneg (by linarith) hlc
    positivity
  have hd0 : 0 ≤ Real.log a - Real.log c := by linarith
  rw [hfac]
  calc (Real.log a - Real.log c) * (Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2)
      ≤ ((a - c) / c) * (3 * Real.log a ^ 2) := mul_le_mul hd hsq hsq0 (le_trans hd0 hd)
    _ = _ := by ring

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- On `ℰ₁ ∩ ℰ₂`, explore plus sub-optimal exploit over a late window is at most `K w`. -/
theorem window_EI_le_late (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U) (t a b : ℕ)
    (ha : (lateStart K β t) ≤ a) (hb : b ≤ t) (ω : Ω U K) (h1 : ω ∈ A.E1late I β t)
    (h2 : ω ∈ E2 (U := U) (K := K) β t) :
    ∑ l ∈ Finset.Ioc a b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      K * w β t := by
  have hz : ∀ l ∈ Finset.Ioc a b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1late, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc (lateStart K β t) t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  have h2' := h2
  simp only [E2, Set.mem_ofPred_eq] at h2'
  refine le_trans ?_ h2'
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
  · intro _ _ _; positivity


/-- On `ℰ₁`, explore plus sub-optimal exploit over a late sub-window `(c, b] ⊆ (a, b]` is at most
the explore count over `(a, b]`. -/
theorem window_EI_le_explore_late (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U)
    (t a c b : ℕ) (ha : (lateStart K β t) ≤ a) (hac : a ≤ c) (hb : b ≤ t) (ω : Ω U K)
    (h1 : ω ∈ A.E1late I β t) :
    ∑ l ∈ Finset.Ioc c b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      ((∑ l ∈ Finset.Ioc a b, explore l ω : ℕ) : ℝ) := by
  have hz : ∀ l ∈ Finset.Ioc c b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1late, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc (lateStart K β t) t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc] at hi ⊢; omega
  · intro _ _ _; positivity



/-- At most one server is assigned to queue `u` in a slot. -/
theorem sum_exploit_le_one_late (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K) :
    ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), A.exploit I u k l ω ≤ 1 := by
  classical
  calc ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), A.exploit I u k l ω
      ≤ ∑ k : Fin K, A.exploit I u k l ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ k : Fin K, (if (A.kappa I l ω).1 u = k then 1 else 0) := by
        apply Finset.sum_le_sum; intro k _
        unfold QUCBRule.exploit; split_ifs with h1 h2 <;> simp_all
    _ = 1 := by rw [Finset.sum_ite_eq]; simp

/-- Pathwise bound behind Lemma 13: on `ℰ₁ ∩ ℰ₂`, `Q_u(l) ≤ Q*_u(l) + K w + ⌊w⌋`. -/
theorem Q_le_on_good_late (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K) (A : QUCBRule U K) (β : ℝ)
    (u : Fin U) (t l : ℕ) (hl₁ : 1 ≤ l) (hlt : l ≤ t) (ω : Ω U K) (h1 : ω ∈ A.E1late I β t)
    (h2 : ω ∈ E2 (U := U) (K := K) β t) :
    (A.Q I u l ω : ℝ) ≤ I.Qstar u l ω + K * w β t + (lateStart K β t) := by
  classical
  have h12 := QueueBandit.QUCB.lemma_12 hUK hK I A u l hl₁ ω
  set g : ℕ → ℕ := fun l' =>
    ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), A.exploit I u k l' ω with hg
  have hsub : Finset.Ioc (l - A.B I u l ω) l ⊆ Finset.Ioc 0 l :=
    Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl
  have hA : ((A.Q I u l ω : ℤ) - I.Qstar u l ω) ≤
      ∑ l' ∈ Finset.Ioc 0 l, (explore l' ω : ℤ) + ∑ l' ∈ Finset.Ioc 0 l, (g l' : ℤ) := by
    refine h12.trans ?_
    rw [← Finset.sum_add_distrib]
    refine le_of_le_of_eq (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by positivity)) ?_
    apply Finset.sum_congr rfl; intro x _; simp [hg]
  -- explore part
  have hE : ∑ l' ∈ Finset.Ioc 0 l, (explore l' ω : ℝ) ≤ K * w β t := by
    have h2' := h2
    simp only [E2, Set.mem_ofPred_eq] at h2'
    refine le_trans ?_ h2'
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
    · intro _ _ _; positivity
  -- exploit part
  have hzero : ∀ l' ∈ Finset.Ioc 0 l, (lateStart K β t) < l' → g l' = 0 := by
    intro l' hl' hlw
    have h1' := h1
    simp only [QUCBRule.E1late, Set.mem_ofPred_eq] at h1'
    have hmem : l' ∈ Finset.Ioc (lateStart K β t) t := by
      simp only [Finset.mem_Ioc] at hl' ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l' hmem
    exact (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
  have hG : ∑ l' ∈ Finset.Ioc 0 l, (g l' : ℝ) ≤ (lateStart K β t) := by
    calc ∑ l' ∈ Finset.Ioc 0 l, (g l' : ℝ)
        ≤ ∑ l' ∈ Finset.Ioc 0 l, (if l' ≤ (lateStart K β t) then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro l' hl'
          by_cases hc : l' ≤ (lateStart K β t)
          · rw [if_pos hc]; exact_mod_cast sum_exploit_le_one_late A I u l' ω
          · rw [if_neg hc, hzero l' hl' (by omega)]; simp
      _ = ((Finset.Ioc 0 l).filter (fun l' => l' ≤ (lateStart K β t))).card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
      _ ≤ (Finset.Ioc 0 (lateStart K β t)).card := by
          gcongr
          intro i hi; simp only [Finset.mem_filter, Finset.mem_Ioc] at hi ⊢; omega
      _ = (lateStart K β t) := by simp
  have hAr : (A.Q I u l ω : ℝ) - I.Qstar u l ω ≤
      ∑ l' ∈ Finset.Ioc 0 l, (explore l' ω : ℝ) + ∑ l' ∈ Finset.Ioc 0 l, (g l' : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hA
    push_cast at this
    exact this
  linarith

end QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB QueueBandit.QUCB.SeedAux in
theorem solution {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (A : QUCBRule U K) (β : ℝ) (hβ : 1 < β) (u : Fin U) (v : ℕ → ℕ) (t : ℕ)
    (hw : 2 / I.eps u ≤ w β t / Real.log t) (hv : (v t : ℝ) + I.vPrime β u t ≤ (t : ℝ) / 2) :
    I.P.real ({ω | (2 / I.eps u + 5) * Real.log t + 30 * K * (I.vPrime β u t * Real.log t ^ 2 / t) <
        (A.Q I u (t - v t) ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t) ≤
      3 / (t : ℝ) ^ 3 + 1 / (t : ℝ) ^ 4 := by
  have : NeZero K := ⟨by omega⟩
  have heps := eps_pos' I u
  have heps1 := eps_le_one' I u
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have htpos : (0 : ℝ) < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp [w] at hw; linarith [div_pos two_pos heps]
    · exact_mod_cast h0
  have hw0 : 0 ≤ w β t := Real.rpow_nonneg htpos.le _
  have hlog : 0 < Real.log t := by
    by_contra hneg
    push Not at hneg
    have : w β t / Real.log t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hw0 hneg
    have : 0 < 2 / I.eps u := by positivity
    linarith
  have hW : 2 * Real.log t ≤ I.eps u * w β t := by
    rw [div_le_div_iff₀ heps hlog] at hw; linarith
  have ht2 : (2 : ℝ) ≤ t := by
    by_contra h; push Not at h
    have : (t : ℕ) < 2 := by exact_mod_cast h
    interval_cases t <;> simp at hlog
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  set v' := I.vPrime β u t with hv'
  have hv'def : v' = 6 * K / I.eps u * w β t := rfl
  have hv'w : I.eps u * v' = 6 * K * w β t := by rw [hv'def]; field_simp
  have hwv' : 12 * w β t ≤ v' := by
    have : 12 * w β t * I.eps u ≤ 6 * K * w β t := by nlinarith
    nlinarith
  have hvt' : v t ≤ t := by
    have : (v t : ℝ) ≤ t := by linarith
    exact_mod_cast this
  set r := t - v t with hr
  have hrR : (r : ℝ) = t - v t := by rw [hr, Nat.cast_sub hvt']
  set m := ⌊v'⌋₊ with hm
  have hv'0 : 0 ≤ v' := by linarith
  have hmv : (m : ℝ) ≤ v' := Nat.floor_le hv'0
  have hmr : m ≤ r := by
    have : (m : ℝ) ≤ r := by rw [hrR]; linarith
    exact_mod_cast this
  have hrmR : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub hmr
  have hrm_ge : (t : ℝ) / 2 ≤ ((r - m : ℕ) : ℝ) := by rw [hrmR, hrR]; linarith
  have hrm1 : 1 ≤ r - m := by
    have : (1 : ℝ) ≤ ((r - m : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hrt : r ≤ t := by omega
  have hwfl : lateStart K β t ≤ r - m := by
    have hK1 : (0 : ℝ) ≤ ((K : ℝ) - 1) * w β t := mul_nonneg (by linarith) hw0
    have h1 : ((lateStart K β t : ℕ) : ℝ) ≤ ((K : ℝ) - 1) * w β t := Nat.floor_le hK1
    have h6 : I.eps u * v' ≤ v' := mul_le_of_le_one_left (by linarith) heps1
    have : ((lateStart K β t : ℕ) : ℝ) ≤ ((r - m : ℕ) : ℝ) := by
      linarith only [h1, h6, hv'w, hrm_ge, hv, hw0]
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have hl2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
    have : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have : 2 ≤ v' := by nlinarith
    have : (1 : ℝ) < m := by have := Nat.lt_floor_add_one v'; linarith
    exact_mod_cast this.le
  have hr1 : 1 ≤ r := by omega
  have hrmr : r - m < r := by omega
  -- the three bad events
  set L14 := {ω | v' < (A.B I u r ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t
  set L15 := {ω : Ω U K | 2 * Real.log t / I.eps u ≤
          (Finset.Icc 1 r).sup' (Finset.nonempty_Icc.mpr hr1) (fun s =>
            ∑ l ∈ Finset.Ioc (r - s) r, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ)))}
  set L10 := {ω : Ω U K | 5 * max (Real.log t)
      ((K : ℝ) * (Real.log (r : ℕ) ^ 3 - Real.log ((r - m : ℕ) : ℝ) ^ 3)) ≤
        ((∑ l ∈ Finset.Ioc (r - m) r, explore l ω : ℕ) : ℝ)}
  -- deterministic bound on the cubic-log increment
  have hcube : 5 * (K : ℝ) * (Real.log (r : ℕ) ^ 3 - Real.log ((r - m : ℕ) : ℝ) ^ 3) ≤
      30 * K * (v' * Real.log t ^ 2 / t) := by
    have hc1 : (1 : ℝ) ≤ ((r - m : ℕ) : ℝ) := by exact_mod_cast hrm1
    have hca : ((r - m : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r m
    have h := log_cube_sub_le (r : ℝ) ((r - m : ℕ) : ℝ) hc1 hca
    have hlr : Real.log (r : ℝ) ≤ Real.log t := Real.log_le_log (by linarith)
      (by exact_mod_cast hrt)
    have hlr0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
    have hsq : Real.log (r : ℝ) ^ 2 ≤ Real.log t ^ 2 := pow_le_pow_left₀ hlr0 hlr 2
    have hfrac : ((r : ℝ) - ((r - m : ℕ) : ℝ)) / ((r - m : ℕ) : ℝ) ≤ v' / (t / 2) := by
      rw [hrmR, sub_sub_cancel, div_le_div_iff₀ (by linarith) (by linarith)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hfrac0 : 0 ≤ ((r : ℝ) - ((r - m : ℕ) : ℝ)) / ((r - m : ℕ) : ℝ) :=
      div_nonneg (by linarith) (by linarith)
    have h3 : 3 * Real.log (r : ℝ) ^ 2 * (((r : ℝ) - ((r - m : ℕ) : ℝ)) / ((r - m : ℕ) : ℝ)) ≤
        3 * Real.log t ^ 2 * (v' / (t / 2)) :=
      mul_le_mul (by linarith) hfrac hfrac0 (by positivity)
    have hK0 : (0 : ℝ) ≤ K := by positivity
    have : 5 * (K : ℝ) * (3 * Real.log t ^ 2 * (v' / (t / 2))) = 30 * K * (v' * Real.log t ^ 2 / t) := by
      field_simp; ring
    calc 5 * (K : ℝ) * (Real.log (r : ℕ) ^ 3 - Real.log ((r - m : ℕ) : ℝ) ^ 3)
        ≤ 5 * K * (3 * Real.log t ^ 2 * (v' / (t / 2))) := by
          apply mul_le_mul_of_nonneg_left (h.trans h3) (by positivity)
      _ = _ := this
  have hsub : {ω | (2 / I.eps u + 5) * Real.log t + 30 * K * (v' * Real.log t ^ 2 / t) <
        (A.Q I u r ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t ⊆ L14 ∪ L15 ∪ L10 := by
    rintro ω ⟨⟨hQ, h1⟩, h2⟩
    simp only [Set.mem_ofPred_eq] at hQ
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨n14, n15⟩, n10⟩ := hnot
    have hB : (A.B I u r ω : ℝ) ≤ v' := by
      by_contra hB; push Not at hB; exact n14 ⟨⟨hB, h1⟩, h2⟩
    have hBm : A.B I u r ω ≤ m := Nat.le_floor hB
    obtain ⟨hBr, hpos⟩ := B_spec A I u r ω
    set b := A.B I u r ω with hb
    have hbr : b < r := by
      have : (b : ℝ) < r := by rw [hrR]; linarith
      exact_mod_cast this
    -- the queue is empty at `r - b`
    have hQ0 : A.Q I u (r - b) ω = 0 := by
      classical
      have hex : ∃ s, s ≤ r ∧ A.Q I u (r - s) ω = 0 := by
        by_contra hne
        have : b = r := by rw [hb]; unfold QUCBRule.B; rw [dif_neg hne]
        omega
      have : b = Nat.find hex := by rw [hb]; unfold QUCBRule.B; rw [dif_pos hex]
      rw [this]; exact (Nat.find_spec hex).2
    have hwin := Q_window_le A I u (r - b) r (by omega) ω
      (fun l hl1 hl2 => hpos l (by omega) hl2)
    rw [hQ0] at hwin
    have hwinR := (Int.cast_le (R := ℝ)).mpr hwin
    push_cast at hwinR
    -- the drift part
    have hAR : ∑ l ∈ Finset.Ioc (r - b) r, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ)) ≤
        2 * Real.log t / I.eps u := by
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · rw [hb0, Nat.sub_zero, Finset.Ioc_self, Finset.sum_empty]; positivity
      · have hmem : b ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨hb0, by omega⟩
        have := Finset.le_sup' (fun s =>
            ∑ l ∈ Finset.Ioc (r - s) r, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ))) hmem
        simp only [L15, Set.mem_ofPred_eq, not_le] at n15
        exact le_trans this n15.le
    -- the explore part
    have hEI := window_EI_le_explore_late I A β u t (r - m) (r - b) r hwfl (by omega) hrt ω h1
    simp only [L10, Set.mem_ofPred_eq, not_le] at n10
    have hmax : 5 * max (Real.log t)
        ((K : ℝ) * (Real.log (r : ℕ) ^ 3 - Real.log ((r - m : ℕ) : ℝ) ^ 3)) ≤
        5 * Real.log t + 5 * K * (Real.log (r : ℕ) ^ 3 - Real.log ((r - m : ℕ) : ℝ) ^ 3) := by
      have hc1 : (1 : ℝ) ≤ ((r - m : ℕ) : ℝ) := by exact_mod_cast hrm1
      have hca : ((r - m : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r m
      have hl0 : 0 ≤ Real.log ((r - m : ℕ) : ℝ) := Real.log_nonneg hc1
      have hl1 : Real.log ((r - m : ℕ) : ℝ) ≤ Real.log (r : ℝ) :=
        Real.log_le_log (by linarith) hca
      have hcub : 0 ≤ Real.log (r : ℕ) ^ 3 - Real.log ((r - m : ℕ) : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ hl0 hl1 3; linarith
      have hK0 : (0 : ℝ) ≤ K := by positivity
      have hKc := mul_nonneg hK0 hcub
      have hmx := max_le (show Real.log t ≤ Real.log t +
          (K : ℝ) * (Real.log (r : ℕ) ^ 3 - Real.log ((r - m : ℕ) : ℝ) ^ 3) by linarith)
        (show (K : ℝ) * (Real.log (r : ℕ) ^ 3 - Real.log ((r - m : ℕ) : ℝ) ^ 3) ≤ Real.log t +
          (K : ℝ) * (Real.log (r : ℕ) ^ 3 - Real.log ((r - m : ℕ) : ℝ) ^ 3) by linarith)
      linarith only [hmx]
    have h2le : 2 * Real.log t / I.eps u = 2 / I.eps u * Real.log t := by ring
    have hfin : (A.Q I u r ω : ℝ) ≤ (2 / I.eps u + 5) * Real.log t +
        30 * K * (v' * Real.log t ^ 2 / t) := by
      linarith only [hwinR, hAR, hEI, n10, hmax, hcube, h2le]
    linarith only [hfin, hQ]
  have hP14 : I.P.real L14 ≤ 2 / (t : ℝ) ^ 3 :=
    QueueBandit.QUCB.lemma_14L hUK hK I A β hβ u v t hw hv
  have hP15 : I.P.real L15 ≤ 1 / (t : ℝ) ^ 3 :=
    QueueBandit.QUCB.lemma_15 hUK hK I u t r hr1 hrt
  have hP10 : I.P.real L10 ≤ 1 / (t : ℝ) ^ 4 :=
    QueueBandit.QUCB.lemma_10_a hUK hK I t (r - m) r ht1 hrm1 hrmr
  calc I.P.real _ ≤ I.P.real (L14 ∪ L15 ∪ L10) := measureReal_mono hsub
    _ ≤ I.P.real (L14 ∪ L15) + I.P.real L10 := measureReal_union_le _ _
    _ ≤ I.P.real L14 + I.P.real L15 + I.P.real L10 := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ 2 / (t : ℝ) ^ 3 + 1 / (t : ℝ) ^ 3 + 1 / (t : ℝ) ^ 4 := by gcongr
    _ = 3 / (t : ℝ) ^ 3 + 1 / (t : ℝ) ^ 4 := by ring

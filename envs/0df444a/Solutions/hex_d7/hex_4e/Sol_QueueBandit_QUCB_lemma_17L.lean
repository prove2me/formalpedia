-- Prove2me | solution 1 for QueueBandit.QUCB.lemma_17L
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:14:00.246459+00:00
-- url     : https://prove2.me/submissions/d64b9ecc-de3e-43cb-aecc-fc3255668012

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1
import Definitions.hex_4a.hex_25.Def_QueueBandit_QUCB_E1late
import Theorems.hex_0a.hex_98.Thm_QueueBandit_QUCB_lemma_12
import Theorems.hex_da.hex_81.Thm_QueueBandit_QUCB_lemma_14L
import Theorems.hex_c9.hex_f9.Thm_QueueBandit_QUCB_lemma_16L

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

open MeasureTheory ProbabilityTheory QueueBandit.QUCB QueueBandit.QUCB.SeedAux in
theorem solution {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (A : QUCBRule U K) (β : ℝ) (hβ : 1 < β) (u : Fin U) (t : ℕ)
    (hw : 2 / I.eps u ≤ w β t / Real.log t) (hv : I.v β u t + I.vPrime β u t ≤ (t : ℝ) / 2) :
    I.P.real ({ω | I.v β u t < (A.B I u t ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t) ≤
      4 / (t : ℝ) ^ 3 + 2 / (t : ℝ) ^ 4 := by
  have : NeZero K := ⟨by omega⟩
  have heps := eps_pos' I u
  have heps1 := eps_le_one' I u
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K := by positivity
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
  set Lg := Real.log (t : ℝ) with hLg
  set v' := I.vPrime β u t with hv'
  have hv'def : v' = 6 * K / I.eps u * w β t := rfl
  have hv'w : I.eps u * v' = 6 * K * w β t := by rw [hv'def]; field_simp
  have hwv' : 12 * w β t ≤ v' := by
    have : 12 * w β t * I.eps u ≤ 6 * K * w β t := by nlinarith
    nlinarith
  set Pt := v' * Lg ^ 2 / t with hPt
  have hv'0 : 0 ≤ v' := by linarith
  have hPt0 : 0 ≤ Pt := by positivity
  set V := I.v β u t with hV
  have hVdef : V = 24 / I.eps u ^ 2 * Lg + 60 * K / I.eps u * Pt := rfl
  set q := Lg / I.eps u with hq
  have hεV : I.eps u * V = 24 * q + 60 * K * Pt := by
    rw [hVdef, hq]; field_simp
  have hqL : Lg ≤ q := by rw [hq, le_div_iff₀ heps]; nlinarith
  have hV0 : 0 ≤ V := by rw [hVdef]; positivity
  have hv't : v' ≤ t / 2 := by linarith
  by_cases hcase : v' ≤ V
  · -- Case `v' ≤ v`: Lemma 14 with `v ≡ 0`.
    have h14 := QueueBandit.QUCB.lemma_14L hUK hK I A β hβ u (fun _ => 0) t hw
      (by show ((0 : ℕ) : ℝ) + v' ≤ (t : ℝ) / 2; push_cast; linarith)
    simp only [Nat.sub_zero] at h14
    have hsub : {ω | V < (A.B I u t ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t ⊆
        {ω | v' < (A.B I u t ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t := by
      rintro ω ⟨⟨hB, h1⟩, h2⟩
      exact ⟨⟨lt_of_le_of_lt hcase hB, h1⟩, h2⟩
    have ht3 : (0 : ℝ) ≤ 2 / (t : ℝ) ^ 3 + 2 / (t : ℝ) ^ 4 := by positivity
    calc I.P.real _ ≤ I.P.real _ := measureReal_mono hsub
      _ ≤ 2 / (t : ℝ) ^ 3 := h14
      _ ≤ 4 / (t : ℝ) ^ 3 + 2 / (t : ℝ) ^ 4 := by
        have : 2 / (t : ℝ) ^ 3 + (2 / (t : ℝ) ^ 3 + 2 / (t : ℝ) ^ 4) =
          4 / (t : ℝ) ^ 3 + 2 / (t : ℝ) ^ 4 := by ring
        linarith
  · -- Case `v < v'`.
    push Not at hcase
    set n := ⌊V⌋₊ with hn
    have hnV : (n : ℝ) ≤ V := Nat.floor_le hV0
    have hnV1 : V - 1 < n := by have := Nat.lt_floor_add_one V; linarith
    have hnt : n ≤ t := by
      have : (n : ℝ) ≤ t := by linarith
      exact_mod_cast this
    set r := t - n with hr
    have hrR : (r : ℝ) = t - n := by rw [hr, Nat.cast_sub hnt]
    have hLg2 : (0.69 : ℝ) < Lg := by
      have ht2 : (2 : ℝ) ≤ t := by
        by_contra h; push Not at h
        have : (t : ℕ) < 2 := by exact_mod_cast h
        interval_cases t <;> simp [hLg] at hlog
      have := Real.log_le_log (by norm_num) ht2
      have := lt_trans (show (0.69 : ℝ) < 0.6931471803 by norm_num) Real.log_two_gt_d9
      linarith
    have hV24 : 24 * Lg ≤ V := by
      have : 24 * Lg ≤ 24 / I.eps u ^ 2 * Lg := by
        apply mul_le_mul_of_nonneg_right _ hlog.le
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have : 0 ≤ 60 * K / I.eps u * Pt := by positivity
      rw [hVdef]; linarith
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hrhalf : (t : ℝ) / 2 ≤ r := by rw [hrR]; linarith
    have hr2 : 2 ≤ r := by
      have : (2 : ℝ) ≤ r := by linarith
      exact_mod_cast this
    have hrt : r ≤ t := by omega
    have hwfl : lateStart K β t ≤ r := by
      have hK1 : (0 : ℝ) ≤ ((K : ℝ) - 1) * w β t := mul_nonneg (by linarith) hw0
      have h1 : ((lateStart K β t : ℕ) : ℝ) ≤ ((K : ℝ) - 1) * w β t := Nat.floor_le hK1
      have h6 : I.eps u * v' ≤ v' := mul_le_of_le_one_left (by linarith) heps1
      have : ((lateStart K β t : ℕ) : ℝ) ≤ r := by
        linarith only [h1, h6, hv'w, hrhalf, hv't, hw0]
      exact_mod_cast this
    have hcard : (Finset.Ioc r t).card = n := by rw [Nat.card_Ioc]; omega
    -- the three bad events
    have h16 := QueueBandit.QUCB.lemma_16L hUK hK I A β hβ u (fun _ => n) t hw
      (by show (n : ℝ) + v' ≤ (t : ℝ) / 2; linarith)
    beta_reduce at h16
    set L16 := {ω | (2 / I.eps u + 5) * Lg + 30 * K * (v' * Lg ^ 2 / t) <
        (A.Q I u r ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t with hL16
    set x := Real.sqrt (6 * n * Lg) with hx
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hxsq : x ^ 2 = 6 * n * Lg := Real.sq_sqrt (by positivity)
    set H := {ω : Ω U K | -(I.eps u * n) + x ≤
      ∑ l ∈ Finset.Ioc r t, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ))} with hH
    set M := (K : ℝ) * (Real.log (t : ℝ) ^ 3 - Real.log (r : ℝ) ^ 3) with hM
    set X := {ω : Ω U K | 2 * M + 4 * Lg ≤ ((∑ l ∈ Finset.Ioc r t, explore l ω : ℕ) : ℝ)} with hX
    -- probability of `H`
    have hPH : I.P.real H ≤ 1 / (t : ℝ) ^ 3 := by
      have hc : 0 ≤ (-(I.eps u * n) + x) + I.eps u * (Finset.Ioc r t).card := by
        rw [hcard]; linarith
      refine (hoeff_AR I u (Finset.Ioc r t) _ hc).trans (le_of_eq ?_)
      rw [hcard, show -(I.eps u * n) + x + I.eps u * n = x by ring, hxsq,
        show -(6 * (n : ℝ) * Lg) / (2 * n) = -(3 * Lg) by field_simp; ring,
        Real.exp_neg, show 3 * Lg = Real.log ((t : ℝ) ^ 3) by rw [Real.log_pow, ← hLg]; norm_num,
        Real.exp_log (by positivity), one_div]
    -- probability of `X`
    have hPX : I.P.real X ≤ 1 / (t : ℝ) ^ 4 := by
      refine (chernoff_explore I (Finset.Ioc r t) (2 * M + 4 * Lg) 1 zero_le_one).trans ?_
      have hsp := sum_exploreProb_le K hK r t hr2 hrt
      have hsp0 : 0 ≤ ∑ l ∈ Finset.Ioc r t, exploreProb K l :=
        Finset.sum_nonneg fun l _ => exploreProb_nonneg K l
      have he : Real.exp 1 - 1 ≤ 2 := by have := Real.exp_one_lt_d9; linarith
      have he0 : 0 ≤ Real.exp 1 - 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have hprod : (Real.exp 1 - 1) * ∑ l ∈ Finset.Ioc r t, exploreProb K l ≤ 2 * M := by
        calc (Real.exp 1 - 1) * ∑ l ∈ Finset.Ioc r t, exploreProb K l
            ≤ 2 * ∑ l ∈ Finset.Ioc r t, exploreProb K l :=
              mul_le_mul_of_nonneg_right he hsp0
          _ ≤ 2 * M := by rw [hM]; linarith
      refine le_trans (Real.exp_le_exp.mpr (show -1 * (2 * M + 4 * Lg) + (Real.exp 1 - 1) *
          ∑ l ∈ Finset.Ioc r t, exploreProb K l ≤ -(4 * Lg) by linarith)) (le_of_eq ?_)
      rw [Real.exp_neg, show 4 * Lg = Real.log ((t : ℝ) ^ 4) by rw [Real.log_pow, ← hLg]; norm_num,
        Real.exp_log (by positivity), one_div]
    -- deterministic facts
    have hxle : x ≤ 12 * q + 15 * K * Pt := by
      rw [hx, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h6a := mul_le_mul_of_nonneg_right hnV (show 0 ≤ 6 * Lg by positivity)
      have h6' : V * (6 * Lg) = 144 * q ^ 2 + 360 * K * Pt * q := by
        rw [hVdef, hq]; field_simp; ring
      have hsq : (12 * q + 15 * K * Pt) ^ 2 = 144 * q ^ 2 + 360 * K * Pt * q +
          225 * (K * Pt) ^ 2 := by ring
      have : 0 ≤ 225 * (K * Pt) ^ 2 := by positivity
      have h6b : 6 * (n : ℝ) * Lg = (n : ℝ) * (6 * Lg) := by ring
      rw [h6b, hsq]
      linarith only [h6a, h6', this]
    have hMle : M ≤ 6 * K * Pt := by
      have h := log_cube_sub_le (t : ℝ) (r : ℝ) (by exact_mod_cast (show 1 ≤ r by omega))
        (by exact_mod_cast hrt)
      have hfrac : ((t : ℝ) - r) / r ≤ 2 * v' / t := by
        rw [div_le_div_iff₀ (by linarith) htpos, hrR]
        have a1 : (n : ℝ) * t ≤ v' * t := mul_le_mul_of_nonneg_right (by linarith) htpos.le
        have a2 : 0 ≤ v' * (t - 2 * n) := mul_nonneg hv'0 (by linarith)
        have a3 : ((t : ℝ) - (t - n)) * t = n * t := by ring
        have a4 : 2 * v' * ((t : ℝ) - n) = v' * t + v' * (t - 2 * n) := by ring
        rw [a3, a4]; linarith only [a1, a2]
      have h2 : 3 * Lg ^ 2 * (((t : ℝ) - r) / r) ≤ 3 * Lg ^ 2 * (2 * v' / t) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      have h3 : (K : ℝ) * (3 * Lg ^ 2 * (2 * v' / t)) = 6 * K * Pt := by
        rw [hPt]; field_simp; ring
      calc M ≤ K * (3 * Lg ^ 2 * (((t : ℝ) - r) / r)) :=
            mul_le_mul_of_nonneg_left h hK0
        _ ≤ K * (3 * Lg ^ 2 * (2 * v' / t)) := mul_le_mul_of_nonneg_left h2 hK0
        _ = 6 * K * Pt := h3
    have hεn : I.eps u * V - 1 ≤ I.eps u * n := by
      have h := mul_lt_mul_of_pos_left hnV1 heps
      have : I.eps u * (V - 1) = I.eps u * V - I.eps u := by ring
      linarith only [h, this, heps1]
    have hT : (2 / I.eps u + 5) * Lg + 30 * K * (v' * Lg ^ 2 / t) = 2 * q + 5 * Lg + 30 * K * Pt := by
      rw [hq, hPt]; ring
    have hKP : 0 ≤ K * Pt := by positivity
    have hsub : {ω | V < (A.B I u t ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t ⊆ L16 ∪ H ∪ X := by
      rintro ω ⟨⟨hB, h1⟩, h2⟩
      simp only [Set.mem_ofPred_eq] at hB
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨n16, nH⟩, nX⟩ := hnot
      have hQr : (A.Q I u r ω : ℝ) ≤ (2 / I.eps u + 5) * Lg + 30 * K * (v' * Lg ^ 2 / t) := by
        by_contra hc; push Not at hc; exact n16 ⟨⟨hc, h1⟩, h2⟩
      simp only [hH, Set.mem_ofPred_eq, not_le] at nH
      simp only [hX, Set.mem_ofPred_eq, not_le] at nX
      have hnB : n < A.B I u t ω := by
        have : (n : ℝ) < A.B I u t ω := lt_of_le_of_lt hnV hB
        exact_mod_cast this
      obtain ⟨hBt, hpos⟩ := B_spec A I u t ω
      have hwin := Q_window_le A I u r t hrt ω (fun l hl1 hl2 => hpos l (by omega) hl2)
      have hQt : A.Q I u t ω ≠ 0 := hpos t (by omega) le_rfl
      have hQt1 : (1 : ℤ) ≤ (A.Q I u t ω : ℤ) := by
        have : 1 ≤ A.Q I u t ω := Nat.one_le_iff_ne_zero.mpr hQt
        exact_mod_cast this
      have hwinR := (Int.cast_le (R := ℝ)).mpr (hQt1.trans hwin)
      push_cast at hwinR
      have hEI := window_EI_le_explore_late I A β u t r r t hwfl le_rfl le_rfl ω h1
      linarith only [hwinR, hEI, hQr, nH, nX, hT, hxle, hMle, hεn, hεV, hqL, hKP, heps1,
        hLg2]
    calc I.P.real _ ≤ I.P.real (L16 ∪ H ∪ X) := measureReal_mono hsub
      _ ≤ I.P.real (L16 ∪ H) + I.P.real X := measureReal_union_le _ _
      _ ≤ I.P.real L16 + I.P.real H + I.P.real X := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ (3 / (t : ℝ) ^ 3 + 1 / (t : ℝ) ^ 4) + 1 / (t : ℝ) ^ 3 + 1 / (t : ℝ) ^ 4 := by
          gcongr
      _ = 4 / (t : ℝ) ^ 3 + 2 / (t : ℝ) ^ 4 := by ring

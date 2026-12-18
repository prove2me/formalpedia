-- Prove2me | solution 1 for ExplainInfoDesign.theorem_3_2_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:44:39.101031+00:00
-- url     : https://prove2.me/submissions/bc69e48a-2520-4d0a-b199-500d0950da72

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set
open ExplainInfoDesign

namespace U1D

lemma cut_mono {K : ℕ} {a : ℕ → ℝ} (h : ∀ i < K, a i ≤ a (i + 1)) :
    ∀ i j, i ≤ j → j ≤ K → a i ≤ a j := by
  intro i j hij hjK
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega))

lemma sig_zero_of_one {K : ℕ} (π : Scheme ℝ K) (θ : ℝ) (i j : Fin K) (hij : i ≠ j)
    (hj : π.sig j θ = 1) : π.sig i θ = 0 := by
  have h1 := π.sum_sig θ
  have h2 : π.sig i θ + π.sig j θ ≤ ∑ s, π.sig s θ := by
    rw [← Finset.sum_pair (f := fun s => π.sig s θ) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => π.sig_nonneg s θ)
  linarith [π.sig_nonneg i θ]

/-- pointwise description of an interval-partitional scheme away from the cut points -/
lemma sig_eq_ind {K : ℕ} (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (θ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθa : ∀ k, θ ≠ a k) (i : Fin K) :
    π.sig i θ = (Ioo (a i) (a (i + 1))).indicator 1 θ := by
  have hex : ∃ k, k ≤ K ∧ θ < a k := ⟨K, le_rfl, lt_of_le_of_ne (haK ▸ hθ.2) (hθa K)⟩
  classical
  have hk0s := Nat.find_spec hex
  have hk0ne : Nat.find hex ≠ 0 := by
    intro h; rw [h, ha0] at hk0s; linarith [hθ.1, hk0s.2]
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
  have hjK : j < K := by omega
  have haj : a j < θ := by
    have : ¬ (θ < a j) := fun h => hmin ⟨by omega, h⟩
    exact lt_of_le_of_ne (not_lt.mp this) (fun h => hθa j h.symm)
  have hJ : θ ∈ Ioo (a (⟨j, hjK⟩ : Fin K)) (a ((⟨j, hjK⟩ : Fin K) + 1)) := by
    refine ⟨haj, ?_⟩; simp only; rw [← hj]; exact hk0s.2
  by_cases hi : θ ∈ Ioo (a i) (a (i + 1))
  · rw [indicator_of_mem hi]; exact hsig i θ hi
  · rw [indicator_of_notMem hi]
    have hne : i ≠ ⟨j, hjK⟩ := by rintro rfl; exact hi hJ
    exact sig_zero_of_one π θ i _ hne (hsig _ θ hJ)

lemma sig_ae_ind {K : ℕ} (F : Measure ℝ) (hF0 : F (Icc (0 : ℝ) 1)ᶜ = 0) (hFac : F ≪ volume)
    (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (i : Fin K) :
    π.sig i =ᵐ[F] (Ioo (a i) (a (i + 1))).indicator 1 := by
  have h1 : ∀ᵐ θ ∂F, θ ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact hF0
  have h2 : ∀ᵐ θ ∂F, ∀ k, θ ≠ a k := by
    rw [ae_all_iff]; intro k
    rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact hFac (Real.volume_singleton)
  filter_upwards [h1, h2] with θ hθ hθa
  exact sig_eq_ind π a ha0 haK hsig θ hθ hθa i

lemma sigProb_part {K : ℕ} (F : Measure ℝ) [IsFiniteMeasure F] (hF0 : F (Icc (0 : ℝ) 1)ᶜ = 0)
    (hFac : F ≪ volume) (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (i : Fin K) :
    sigProb F π i = F.real (Ioo (a i) (a (i + 1))) := by
  unfold sigProb
  rw [integral_congr_ae (sig_ae_ind F hF0 hFac π a ha0 haK hsig i),
    integral_indicator_one measurableSet_Ioo]

lemma moment_part {K : ℕ} (F : Measure ℝ) (hF0 : F (Icc (0 : ℝ) 1)ᶜ = 0)
    (hFac : F ≪ volume) (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (i : Fin K) :
    ∫ θ, π.sig i θ • θ ∂F = ∫ θ in Ioo (a i) (a (i + 1)), θ ∂F := by
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [sig_ae_ind F hF0 hFac π a ha0 haK hsig i] with θ hθ
  rw [hθ]; by_cases h : θ ∈ Ioo (a i) (a (i + 1)) <;> simp [h]

lemma postMean_part {K : ℕ} (F : Measure ℝ) [IsFiniteMeasure F] (hF0 : F (Icc (0 : ℝ) 1)ᶜ = 0)
    (hFac : F ≪ volume) (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (i : Fin K) :
    postMean F π i = (F.real (Ioo (a i) (a (i + 1))))⁻¹ *
      ∫ θ in Ioo (a i) (a (i + 1)), θ ∂F := by
  unfold postMean
  rw [sigProb_part F hF0 hFac π a ha0 haK hsig i, moment_part F hF0 hFac π a ha0 haK hsig i,
    smul_eq_mul]

lemma sum_sigProb {K : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (π : Scheme ℝ K) :
    ∑ s, sigProb F π s = 1 := by
  unfold sigProb
  have hint : ∀ s, Integrable (π.sig s) F := fun s =>
    Integrable.of_bound (C := 1) (π.measurable_sig s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]
        have h2 : π.sig s θ ≤ ∑ t, π.sig t θ :=
          Finset.single_le_sum (fun t _ => π.sig_nonneg t θ) (Finset.mem_univ s)
        rw [π.sum_sig θ] at h2; exact h2)
  rw [← integral_finsetSum _ (fun s _ => hint s)]
  simp [π.sum_sig]

lemma sigProb_nonneg {K : ℕ} (F : Measure ℝ) (π : Scheme ℝ K) (s : Fin K) :
    0 ≤ sigProb F π s := integral_nonneg (π.sig_nonneg s)

/-- expected utility is at most one when `0 ≤ u ≤ 1` everywhere -/
lemma expUtil_le_one {K : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (u : ℝ → ℝ)
    (hu1 : ∀ x, u x ≤ 1) (π : Scheme ℝ K) : expUtil F u π ≤ 1 := by
  unfold expUtil
  calc ∑ s, sigProb F π s * u (postMean F π s) ≤ ∑ s, sigProb F π s :=
        Finset.sum_le_sum fun s _ => by
          have := sigProb_nonneg F π s; nlinarith [hu1 (postMean F π s)]
    _ = 1 := sum_sigProb F π

lemma Ioo_disj {K : ℕ} {a : ℕ → ℝ} (hmono : ∀ i < K, a i ≤ a (i + 1)) (i j : Fin K) (x : ℝ)
    (hi : x ∈ Ioo (a i) (a (i + 1))) (hj : x ∈ Ioo (a j) (a (j + 1))) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have := cut_mono hmono (i + 1) j (by omega) (by omega); linarith [hi.2, hj.1]
  · have := cut_mono hmono (j + 1) i (by omega) (by omega); linarith [hj.2, hi.1]

end U1D

namespace U1D

lemma sum_le_of_two {K : ℕ} (t m : Fin K → ℝ) (p q B : ℝ)
    (hm : ∀ k, t k ≠ 0 → m k = p ∨ m k = q)
    (hinj : ∀ k l, t k ≠ 0 → t l ≠ 0 → m k = m l → k = l)
    (h1 : ∀ k, t k ≠ 0 → t k ≤ B)
    (h2 : ∀ k l, t k ≠ 0 → t l ≠ 0 → m k = p → m l = q → t k + t l ≤ B) (hB : 0 ≤ B) :
    ∑ k, t k ≤ B := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  set S := Finset.univ.filter (fun k => t k ≠ 0) with hS
  have hmem : ∀ k, k ∈ S ↔ t k ≠ 0 := fun k => by simp [hS]
  have hcard : S.card ≤ 2 := by
    have := Finset.card_le_card_of_injOn m (t := ({p, q} : Finset ℝ))
      (by intro k hk; have := hm k ((hmem k).1 hk); simp only [Finset.coe_insert,
        Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]; exact this)
      (by intro k hk l hl e; exact hinj k l ((hmem k).1 hk) ((hmem l).1 hl) e)
    have h2c : ({p, q} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    omega
  obtain h | h | h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · rw [Finset.card_eq_zero.mp h]; simpa using hB
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    rw [hx, Finset.sum_singleton]
    exact h1 x ((hmem x).1 (by rw [hx]; simp))
  · obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp h
    have tx := (hmem x).1 (by rw [hxy']; simp)
    have ty := (hmem y).1 (by rw [hxy']; simp)
    rw [hxy', Finset.sum_pair hxy]
    have hne : m x ≠ m y := fun e => hxy (hinj x y tx ty e)
    rcases hm x tx with hx | hx <;> rcases hm y ty with hy | hy
    · exact absurd (hx.trans hy.symm) hne
    · exact h2 x y tx ty hx hy
    · rw [add_comm]; exact h2 y x ty tx hy hx
    · exact absurd (hx.trans hy.symm) hne

noncomputable def u32 : ℝ → ℝ := ({1/3, 2/3} : Set ℝ).indicator (fun _ => (1 : ℝ))

lemma u32_eq (x : ℝ) : u32 x = if x = 1/3 ∨ x = 2/3 then 1 else 0 := by
  unfold u32; by_cases h : x = 1/3 ∨ x = 2/3
  · rw [if_pos h, indicator_of_mem (by simpa using h)]
  · rw [if_neg h, indicator_of_notMem (by simpa using h)]

lemma u32_le (x : ℝ) : u32 x ≤ 1 := by rw [u32_eq]; split_ifs <;> norm_num
lemma u32_nonneg (x : ℝ) : 0 ≤ u32 x := by rw [u32_eq]; split_ifs <;> norm_num

lemma u32_util : IsUtility stateInterval u32 :=
  ⟨(IsClosed.upperSemicontinuous_indicator (Set.toFinite _).isClosed zero_le_one).upperSemicontinuousOn _,
    fun x _ => ⟨u32_nonneg x, u32_le x⟩⟩

instance unif_prob : IsProbabilityMeasure unifUnit := ⟨by simp [unifUnit]⟩

lemma unif_null : unifUnit (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [unifUnit, Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty]

lemma unif_ac : unifUnit ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self

lemma unif_real_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unifUnit.real (Ioo a b) = b - a := by
  rw [unifUnit, measureReal_restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)), Real.volume_real_Ioo_of_le hab]

lemma unif_int_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ θ in Ioo a b, θ ∂unifUnit = (b ^ 2 - a ^ 2) / 2 := by
  rw [unifUnit, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_id]

lemma part_le {K : ℕ} (π : Scheme ℝ K) (hπ : IsIntervalPartitional K π) :
    expUtil unifUnit u32 π ≤ 2 / 3 := by
  obtain ⟨a, ha0, haK, hmono, hsig⟩ := hπ
  have hr : ∀ k ≤ K, 0 ≤ a k ∧ a k ≤ 1 := fun k hk =>
    ⟨ha0 ▸ cut_mono hmono 0 k (Nat.zero_le _) hk, haK ▸ cut_mono hmono k K hk le_rfl⟩
  set t : Fin K → ℝ := fun i => (a (i + 1) - a i) * u32 ((a i + a (i + 1)) / 2) with ht
  set m : Fin K → ℝ := fun i => (a i + a (i + 1)) / 2 with hmdef
  have key : ∀ i : Fin K, sigProb unifUnit π i * u32 (postMean unifUnit π i) = t i := by
    intro i
    have h0 := hr i (by omega); have h1 := hr (i + 1) (by omega)
    have hle := hmono i i.2
    rw [sigProb_part unifUnit unif_null unif_ac π a ha0 haK hsig i,
      postMean_part unifUnit unif_null unif_ac π a ha0 haK hsig i,
      unif_real_Ioo h0.1 hle h1.2, unif_int_Ioo h0.1 hle h1.2]
    by_cases hL : a (i + 1) - a i = 0
    · simp only [ht]; rw [hL, zero_mul, zero_mul]
    · simp only [ht]; congr 2
      field_simp; ring
  have hEU : expUtil unifUnit u32 π = ∑ i, t i := by
    unfold expUtil; exact Finset.sum_congr rfl fun i _ => key i
  rw [hEU]
  -- facts about nonzero terms
  have hnz : ∀ k, t k ≠ 0 → t k = a (k + 1) - a k ∧ 0 < a (k + 1) - a k ∧
      (m k = 1/3 ∨ m k = 2/3) := by
    intro k hk
    have hle := hmono k k.2
    simp only [ht, hmdef] at hk ⊢
    rw [u32_eq] at hk ⊢
    split_ifs at hk ⊢ with hc
    · refine ⟨mul_one _, ?_, hc⟩
      rcases lt_or_eq_of_le hle with h | h
      · linarith
      · exact absurd (by rw [h]; ring) hk
    · exact absurd (mul_zero _) hk
  apply sum_le_of_two t m (1/3) (2/3) (2/3) (fun k hk => (hnz k hk).2.2)
  · intro k l hk hl e
    obtain ⟨-, hLk, -⟩ := hnz k hk
    obtain ⟨-, hLl, -⟩ := hnz l hl
    refine Ioo_disj hmono k l (m k) ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [hmdef] at e ⊢ <;> linarith
  · intro k hk
    obtain ⟨htk, -, hmk⟩ := hnz k hk
    have h0 := hr k (by omega); have h1 := hr (k + 1) (by omega)
    simp only [hmdef] at hmk
    rw [htk]; rcases hmk with h | h <;> linarith
  · intro k l hk hl hmk hml
    obtain ⟨htk, hLk, -⟩ := hnz k hk
    obtain ⟨htl, hLl, -⟩ := hnz l hl
    simp only [hmdef] at hmk hml
    rw [htk, htl]
    rcases lt_trichotomy (k : ℕ) l with h | h | h
    · have := cut_mono hmono (k + 1) l (by omega) (by omega); linarith
    · have : k = l := Fin.ext h
      subst this; linarith
    · have := cut_mono hmono (l + 1) k (by omega) (by omega); linarith
  · norm_num

noncomputable def cl (θ : ℝ) : ℝ := max 0 (min θ 1)

lemma cl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
lemma cl_nonneg (θ : ℝ) : 0 ≤ cl θ := le_max_left _ _
lemma cl_le (θ : ℝ) : cl θ ≤ 1 := max_le zero_le_one (min_le_right _ _)
lemma cl_eq {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) : cl θ = θ := by
  unfold cl; rw [min_eq_left h.2, max_eq_right h.1]

noncomputable def g32 (n : ℕ) (θ : ℝ) : ℝ := if n = 0 then 1 - cl θ else if n = 1 then cl θ else 0

lemma g32_meas (n : ℕ) : Measurable (g32 n) := by
  by_cases h0 : n = 0
  · have : g32 n = fun θ => 1 - cl θ := by funext θ; simp [g32, h0]
    rw [this]; exact (measurable_const.sub cl_cont.measurable)
  · by_cases h1 : n = 1
    · have : g32 n = fun θ => cl θ := by funext θ; simp [g32, h1]
      rw [this]; exact cl_cont.measurable
    · have : g32 n = fun θ => 0 := by funext θ; simp [g32, h0, h1]
      rw [this]; exact measurable_const

noncomputable def sch32 (K : ℕ) (hK : 2 ≤ K) : Scheme ℝ K where
  sig s := g32 s.val
  measurable_sig s := g32_meas _
  sig_nonneg s θ := by
    unfold g32; split_ifs
    · linarith [cl_le θ]
    · exact cl_nonneg θ
    · exact le_rfl
  sum_sig θ := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    rw [Fin.sum_univ_eq_sum_range (fun n => g32 n θ) (m + 2), Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp [g32]

lemma intIcc (f : ℝ → ℝ) : ∫ θ, f θ ∂unifUnit = ∫ θ in (0 : ℝ)..1, f θ := by
  rw [unifUnit, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

lemma eqOn_cl (f : ℝ → ℝ → ℝ) : EqOn (fun θ => f (cl θ) θ) (fun θ => f θ θ) (uIcc 0 1) := by
  intro θ hθ; rw [uIcc_of_le zero_le_one] at hθ; simp only [cl_eq hθ]

lemma I0 : ∫ θ, g32 0 θ ∂unifUnit = 1 / 2 := by
  rw [intIcc, show (fun θ => g32 0 θ) = fun θ => (fun c (_ : ℝ) => 1 - c) (cl θ) θ from by
    funext θ; simp [g32], intervalIntegral.integral_congr (eqOn_cl (fun c _ => 1 - c))]
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id]; norm_num

lemma I1 : ∫ θ, g32 1 θ ∂unifUnit = 1 / 2 := by
  rw [intIcc, show (fun θ => g32 1 θ) = fun θ => (fun c (_ : ℝ) => c) (cl θ) θ from by
    funext θ; simp [g32], intervalIntegral.integral_congr (eqOn_cl (fun c _ => c))]
  rw [integral_id]; norm_num

lemma M0 : ∫ θ, g32 0 θ • θ ∂unifUnit = 1 / 6 := by
  rw [intIcc, show (fun θ => g32 0 θ • θ) = fun θ => (fun c (x : ℝ) => (1 - c) * x) (cl θ) θ from by
    funext θ; simp [g32], intervalIntegral.integral_congr (eqOn_cl (fun c x => (1 - c) * x))]
  rw [show (fun θ : ℝ => (1 - θ) * θ) = fun θ => θ - θ ^ 2 from by funext θ; ring,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]; norm_num

lemma M1 : ∫ θ, g32 1 θ • θ ∂unifUnit = 1 / 3 := by
  rw [intIcc, show (fun θ => g32 1 θ • θ) = fun θ => (fun c (x : ℝ) => c * x) (cl θ) θ from by
    funext θ; simp [g32], intervalIntegral.integral_congr (eqOn_cl (fun c x => c * x))]
  rw [show (fun θ : ℝ => θ * θ) = fun θ => θ ^ 2 from by funext θ; ring, integral_pow]; norm_num

lemma opt_ge (K : ℕ) (hK : 2 ≤ K) : 1 ≤ OPT unifUnit u32 K := by
  have hbdd : BddAbove (Set.range fun π : Scheme ℝ K => expUtil unifUnit u32 π) :=
    ⟨1, by rintro _ ⟨π, rfl⟩; exact expUtil_le_one unifUnit u32 u32_le π⟩
  refine le_trans ?_ (le_ciSup hbdd (sch32 K hK))
  have hterm : ∀ s : Fin K, sigProb unifUnit (sch32 K hK) s * u32 (postMean unifUnit (sch32 K hK) s)
      = sigProb unifUnit (sch32 K hK) s := by
    intro s
    unfold postMean sigProb
    show (∫ θ, g32 s.val θ ∂unifUnit) * u32 ((∫ θ, g32 s.val θ ∂unifUnit)⁻¹ •
      ∫ θ, g32 s.val θ • θ ∂unifUnit) = ∫ θ, g32 s.val θ ∂unifUnit
    by_cases h0 : s.val = 0
    · rw [h0, I0, M0, u32_eq, if_pos (by norm_num)]; ring
    · by_cases h1 : s.val = 1
      · rw [h1, I1, M1, u32_eq, if_pos (by norm_num)]; ring
      · have : (fun θ => g32 s.val θ) = fun _ => 0 := by funext θ; simp [g32, h0, h1]
        rw [this]; simp
  unfold expUtil
  rw [Finset.sum_congr rfl fun s _ => hterm s, sum_sigProb]

end U1D

theorem solution : ∃ u : ℝ → ℝ, IsUtility stateInterval u ∧ ∀ K K' : ℕ, 2 ≤ K → 3 ≤ K' →
    0 < OPT unifUnit u K ∧ OPTpart unifUnit u K' ≤ (2 / 3 : ℝ) * OPT unifUnit u K := by
  refine ⟨U1D.u32, U1D.u32_util, fun K K' hK _ => ?_⟩
  have h1 := U1D.opt_ge K hK
  refine ⟨by linarith, ?_⟩
  have : OPTpart unifUnit U1D.u32 K' ≤ 2 / 3 :=
    Real.iSup_le (fun π => U1D.part_le π.1 π.2) (by norm_num)
  nlinarith

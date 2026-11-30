-- Prove2me | solution 1 for FoundationsML.MultiClass.neural_network_margin_bound_odd_sigmoid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:53.738386+00:00
-- url     : https://prove2.me/submissions/6777f2cf-6969-499d-8040-afb6172c2bf3

import Mathlib
import Theorems.hex_b4.hex_ef.Thm_FoundationsML_MultiClass_uniform_deviation_lipschitz_cost_family
import Theorems.hex_40.hex_4f.Thm_FoundationsML_MultiClass_margin_cost_dyadic_scale_comparison
import Theorems.hex_2b.hex_24.Thm_FoundationsML_MultiClass_neural_network_gaussian_complexity_recursion_odd_bounded_sup
import Theorems.hex_32.hex_c1.Thm_FoundationsML_MultiClass_empirical_rademacher_le_sqrt_pi_div_two_gaussian_bounded_class

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Pointwise

namespace KPT13OAux

noncomputable abbrev γn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

lemma coord_integrable (n : ℕ) (i : Fin n) : Integrable (fun g : Fin n → ℝ => g i) (γn n) :=
  ((memLp_id_gaussianReal 1).comp_measurePreserving (measurePreserving_eval _ i)).integrable le_rfl

/-- the single-function Gaussian statistic -/
noncomputable def W (n : ℕ) (g v : Fin n → ℝ) : ℝ := |(1 / (n : ℝ)) * ∑ i, g i * v i|

noncomputable def G (n : ℕ) (V : Set (Fin n → ℝ)) (g : Fin n → ℝ) : ℝ := ⨆ v : V, W n g v

lemma W_nonneg (n : ℕ) (g v : Fin n → ℝ) : 0 ≤ W n g v := abs_nonneg _

lemma W_le (n : ℕ) (g v : Fin n → ℝ) : W n g v ≤ (1 / (n : ℝ)) * ‖v‖ * ∑ i, |g i| := by
  unfold W
  rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  gcongr
  calc |∑ i, g i * v i| ≤ ∑ i, |g i * v i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖v‖ * |g i| := by
        gcongr with i; rw [abs_mul, mul_comm]; gcongr
        exact (Real.norm_eq_abs (v i)).symm ▸ norm_le_pi_norm v i
    _ = ‖v‖ * ∑ i, |g i| := by rw [mul_sum]

lemma W_sub (n : ℕ) (g g' v : Fin n → ℝ) :
    W n g v ≤ W n g' v + (1 / (n : ℝ)) * ‖v‖ * ∑ i, |g i - g' i| := by
  have : W n g v ≤ W n g' v + W n (g - g') v := by
    unfold W
    calc |(1 / (n : ℝ)) * ∑ i, g i * v i|
        = |(1 / (n : ℝ)) * ∑ i, g' i * v i + (1 / (n : ℝ)) * ∑ i, (g - g') i * v i| := by
          congr 1; rw [← mul_add, ← sum_add_distrib]; congr 1; apply sum_congr rfl; intro i _
          simp only [Pi.sub_apply]; ring
      _ ≤ _ := abs_add_le _ _
  refine this.trans ?_
  have h2 := W_le n (g - g') v
  simp only [Pi.sub_apply] at h2
  linarith

lemma W_neg (n : ℕ) (g v : Fin n → ℝ) : W n g (-v) = W n g v := by
  unfold W; rw [← abs_neg]; congr 1; simp [mul_neg, sum_neg_distrib]

lemma W_zero (n : ℕ) (g : Fin n → ℝ) : W n g 0 = 0 := by simp [W]

lemma W_smul (n : ℕ) (g v : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a) : W n g (a • v) = a * W n g v := by
  unfold W
  rw [← abs_of_nonneg ha, ← abs_mul, abs_of_nonneg ha]; congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_sum]; apply sum_congr rfl; intro i _; ring

lemma W_convex (n : ℕ) (g : Fin n → ℝ) : ConvexOn ℝ Set.univ (W n g) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  unfold W
  have e : (1 / (n : ℝ)) * ∑ i, g i * (a • x + b • y) i =
      a * ((1 / (n : ℝ)) * ∑ i, g i * x i) + b * ((1 / (n : ℝ)) * ∑ i, g i * y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  rw [e, smul_eq_mul, smul_eq_mul]
  calc |a * ((1 / (n : ℝ)) * ∑ i, g i * x i) + b * ((1 / (n : ℝ)) * ∑ i, g i * y i)|
      ≤ |a * ((1 / (n : ℝ)) * ∑ i, g i * x i)| + |b * ((1 / (n : ℝ)) * ∑ i, g i * y i)| :=
        abs_add_le _ _
    _ = _ := by rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]

lemma bound_of_bounded {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) :
    ∃ R, 0 ≤ R ∧ ∀ v ∈ V, ‖v‖ ≤ R := by
  obtain ⟨R, hR⟩ := hV.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun v hv => (hR v hv).trans (le_max_left _ _)⟩

lemma bdd {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) (g : Fin n → ℝ) :
    BddAbove (Set.range fun v : V => W n g v) := by
  obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
  refine ⟨(1 / (n : ℝ)) * R * ∑ i, |g i|, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact (W_le n g v).trans (by gcongr; exact hR v v.2)

lemma G_nonneg (n : ℕ) (V : Set (Fin n → ℝ)) (g : Fin n → ℝ) : 0 ≤ G n V g :=
  Real.iSup_nonneg fun v => W_nonneg n g v

lemma le_G {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) (g : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : v ∈ V) : W n g v ≤ G n V g :=
  le_ciSup (f := fun v : V => W n g v) (bdd hV g) ⟨v, hv⟩

lemma G_le {n : ℕ} {V : Set (Fin n → ℝ)} (g : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v ∈ V, W n g v ≤ c) : G n V g ≤ c := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · unfold G
    haveI : IsEmpty (∅ : Set (Fin n → ℝ)) := Set.isEmpty_coe_sort.2 rfl
    rw [Real.iSup_of_isEmpty]; exact hc
  · haveI : Nonempty V := hne.to_subtype
    exact ciSup_le fun v => h v v.2

lemma G_mono {n : ℕ} {V V' : Set (Fin n → ℝ)} (hV' : Bornology.IsBounded V') (hsub : V ⊆ V')
    (g : Fin n → ℝ) : G n V g ≤ G n V' g :=
  G_le g (G_nonneg n V' g) fun v hv => le_G hV' g (hsub hv)

lemma G_bound {n : ℕ} {V : Set (Fin n → ℝ)} {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ v ∈ V, ‖v‖ ≤ R)
    (g : Fin n → ℝ) : G n V g ≤ (1 / (n : ℝ)) * R * ∑ i, |g i| :=
  G_le g (by positivity) fun v hv => (W_le n g v).trans (by gcongr; exact hR v hv)

lemma G_lip {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) :
    ∃ R, 0 ≤ R ∧ ∀ g g' : Fin n → ℝ, G n V g ≤ G n V g' + (1 / (n : ℝ)) * R * ∑ i, |g i - g' i| := by
  obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
  refine ⟨R, hR0, fun g g' => ?_⟩
  refine G_le g (by have := G_nonneg n V g'; positivity) fun v hv => ?_
  refine (W_sub n g g' v).trans ?_
  have h1 := le_G hV g' hv
  have h2 : (1 / (n : ℝ)) * ‖v‖ * ∑ i, |g i - g' i| ≤ (1 / (n : ℝ)) * R * ∑ i, |g i - g' i| := by
    gcongr; exact hR v hv
  linarith

lemma G_continuous {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) :
    Continuous (G n V) := by
  obtain ⟨R, hR0, h⟩ := G_lip hV
  refine (LipschitzWith.of_le_add_mul' R fun g g' => (h g g').trans ?_).continuous
  have hs : ∑ i, |g i - g' i| ≤ n * dist g g' := by
    calc ∑ i, |g i - g' i| ≤ ∑ _i : Fin n, dist g g' := by
          gcongr with i; rw [← Real.dist_eq]; exact dist_le_pi_dist g g' i
      _ = n * dist g g' := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [G_nonneg, dist_nonneg, hR0]
    exact mul_nonneg hR0 dist_nonneg
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : (1 / (n : ℝ)) * R * ∑ i, |g i - g' i| ≤ R * dist g g' := by
      calc (1 / (n : ℝ)) * R * ∑ i, |g i - g' i| ≤ (1 / (n : ℝ)) * R * (n * dist g g') := by gcongr
        _ = R * dist g g' := by field_simp
    linarith

lemma G_integrable {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) :
    Integrable (G n V) (γn n) := by
  obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
  refine Integrable.mono' ((integrable_finsetSum univ fun i _ => (coord_integrable n i).abs).const_mul
    ((1 / (n : ℝ)) * R)) (G_continuous hV).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun g => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg n V g)]
  exact G_bound hR0 hR g


lemma comp_bounded {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) (σ : ℝ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hσ0 : σ 0 = 0) (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|) :
    Bornology.IsBounded ((fun v : Fin n → ℝ => fun i => σ (v i)) '' V) := by
  obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
  rw [isBounded_iff_forall_norm_le]
  refine ⟨L * R, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have := hσL (v i) 0
  rw [hσ0, sub_zero, sub_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ hL)
  exact ((Real.norm_eq_abs (v i)) ▸ norm_le_pi_norm v i).trans (hR v hv)


lemma lim_Q {S : Type} [MeasurableSpace S] (P : Measure (S × Bool)) [IsProbabilityMeasure P]
    {n : ℕ} (Z : Fin n → S × Bool) (ψ : ℝ → ℝ) (hψc : Continuous ψ) (hψb : ∀ x, |ψ x| ≤ 1)
    (c : ℝ) (fN : ℕ → S → ℝ) (f : S → ℝ) (hm : ∀ N, Measurable (fN N))
    (hlim : ∀ x, Tendsto (fun N => fN N x) atTop (𝓝 (f x)))
    (hQ : ∀ N, ∫ z, ψ ((if z.2 then (1 : ℝ) else -1) * fN N z.1) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ ((if (Z i).2 then (1 : ℝ) else -1) * fN N (Z i).1) + c) :
    ∫ z, ψ ((if z.2 then (1 : ℝ) else -1) * f z.1) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1) + c := by
  have hpt : ∀ z : S × Bool, Tendsto (fun N => ψ ((if z.2 then (1 : ℝ) else -1) * fN N z.1))
      atTop (𝓝 (ψ ((if z.2 then (1 : ℝ) else -1) * f z.1))) := fun z =>
    (hψc.tendsto _).comp ((hlim z.1).const_mul _)
  have hy : Measurable fun z : S × Bool => (if z.2 then (1 : ℝ) else -1) :=
    (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else -1)).comp measurable_snd
  have h1 := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1 : ℝ))
    (fun N => (hψc.measurable.comp (hy.mul ((hm N).comp measurable_fst))).aestronglyMeasurable)
    (integrable_const 1)
    (fun N => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hψb _) (ae_of_all _ hpt)
  have h2 := ((tendsto_finsetSum (univ : Finset (Fin n)) fun i _ => hpt (Z i)).const_mul
    (1 / (n : ℝ))).add_const c
  exact le_of_tendsto_of_tendsto' h1 h2 hQ

/-- sign flip by a fixed pattern is a bijection of sign vectors -/
lemma sum_flip {n : ℕ} (b : Fin n → Bool) (T : (Fin n → Bool) → ℝ) :
    ∑ σ : Fin n → Bool, T (fun i => if b i then σ i else !σ i) = ∑ σ, T σ := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun σ i => if b i then σ i else !σ i
      invFun := fun σ i => if b i then σ i else !σ i
      left_inv := fun σ => by funext i; by_cases h : b i <;> simp [h]
      right_inv := fun σ => by funext i; by_cases h : b i <;> simp [h] }
  exact Fintype.sum_equiv e _ _ fun σ => rfl

lemma sign_flip {s b : Bool} :
    (if s then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1) =
      if (if b then s else !s) then (1 : ℝ) else -1 := by
  cases s <;> cases b <;> norm_num


lemma step {n : ℕ} (hn : 0 < n) (φ : ℝ → ℝ) (hφa : Antitone φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x ≤ 0, 1 ≤ φ x) (L κ C : ℝ) (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (f : Fin n → ℝ) (p s : ℝ)
    (h : p > (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (f i / δ) + 2 * κ * L / δ * C +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + s) :
    p > (⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, min (φ (f i / (2⁻¹ : ℝ) ^ (k + 1))) 1 +
        κ * (L * 2 ^ (k + 1)) * C + Real.sqrt (Real.log (k + 1) / n))) + s := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hbddδ : BddBelow (Set.range fun δ : Set.Ioc (0 : ℝ) 1 =>
      (1 / (n : ℝ)) * ∑ i, φ (f i / δ) + 2 * κ * L / δ * C +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨δ, rfl⟩
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, φ (f i / δ) :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => hφ0 _)
    have h2 : 0 ≤ 2 * κ * L / δ * C :=
      mul_nonneg (div_nonneg (by positivity) δ.2.1.le) hC
    have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / δ)) / n)
    linarith
  obtain ⟨δ, hδ⟩ := exists_lt_of_ciInf_lt (show _ < p - s by linarith)
  have hδ0 : 0 < (δ : ℝ) := δ.2.1
  have hδ1 : (δ : ℝ) ≤ 1 := δ.2.2
  let ψ : ℝ → ℝ := fun x => min (φ x) 1
  have hψa : Antitone ψ := fun a b hab => min_le_min (hφa hab) le_rfl
  have hψ1 : ∀ x ≤ 0, ψ x = 1 := fun x hx => min_eq_right (hφ1 x hx)
  obtain ⟨k, hk1, -, -, h2⟩ := FoundationsML.MultiClass.margin_cost_dyadic_scale_comparison hn L
    (κ / 4 * C) hL (by positivity) ψ hψa hψ1 f δ hδ0 hδ1
  rw [show 4 * (L * 2 ^ k) * (κ / 4 * C) = κ * (L * 2 ^ k) * C by ring,
    show 8 * L / (δ : ℝ) * (κ / 4 * C) = 2 * κ * L / δ * C by ring] at h2
  have hψφ : (1 / (n : ℝ)) * ∑ i, ψ (f i / δ) ≤ (1 / (n : ℝ)) * ∑ i, φ (f i / δ) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => min_le_left _ _) (by positivity)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbddk : BddBelow (Set.range fun k : ℕ =>
      (1 / (n : ℝ)) * ∑ i, min (φ (f i / (2⁻¹ : ℝ) ^ (k + 1))) 1 +
        κ * (L * 2 ^ (k + 1)) * C + Real.sqrt (Real.log (k + 1) / n)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨k, rfl⟩
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, min (φ (f i / (2⁻¹ : ℝ) ^ (k + 1))) 1 :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => le_min (hφ0 _) zero_le_one)
    have h2 : 0 ≤ κ * (L * 2 ^ (k + 1)) * C := by positivity
    have h3 := Real.sqrt_nonneg (Real.log (k + 1) / n)
    linarith
  have hle := ciInf_le hbddk k'
  simp only [ψ] at h2 hψφ
  push_cast at h2
  linarith


lemma btw_key (a b x : ℝ) (h1 : min a b ≤ x) (h2 : x ≤ max a b) :
    |x - b| ≤ |a - b| ∧ |x| ≤ max |a| |b| := by
  have n1 := neg_abs_le a; have n2 := le_abs_self a
  have n3 := neg_abs_le b; have n4 := le_abs_self b
  have m1 := le_max_left |a| |b|; have m2 := le_max_right |a| |b|
  rcases le_total a b with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    refine ⟨?_, ?_⟩
    · rw [abs_le, abs_of_nonpos (by linarith : a - b ≤ 0)]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    refine ⟨?_, ?_⟩
    · rw [abs_le, abs_of_nonneg (by linarith : 0 ≤ a - b)]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

lemma rat_approx_abs {m : ℕ} (w : Fin m → ℝ) :
    ∃ q : ℕ → Fin m → ℚ, (∀ r i, |(q r i : ℝ)| ≤ |w i|) ∧
      ∀ i, Tendsto (fun r => (q r i : ℝ)) atTop (𝓝 (w i)) := by
  have hρ : ∀ (r : ℕ) (i : Fin m), ∃ ρ : ℚ, |(ρ : ℝ)| ≤ |w i| ∧
      |(ρ : ℝ) - w i| ≤ |w i| / ((r : ℝ) + 2) := by
    intro r i
    have hr : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    have hε : 0 < 1 / ((r : ℝ) + 2) := by positivity
    have hε1 : 1 / ((r : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hr]; linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]
    set c : ℝ := 1 - 1 / ((r : ℝ) + 2) with hc
    have hc0 : 0 ≤ c := by rw [hc]; linarith
    have hc1 : c ≤ 1 := by rw [hc]; linarith
    by_cases hw : w i = 0
    · exact ⟨0, by simp [hw], by simp [hw]⟩
    · have hlt : min (c * w i) (w i) < max (c * w i) (w i) := by
        rw [min_lt_max]
        intro h
        have : (1 - c) * w i = 0 := by linarith
        rcases mul_eq_zero.1 this with h1 | h1
        · rw [hc] at h1; linarith
        · exact hw h1
      obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn hlt
      have hcw : |c * w i| ≤ |w i| := by
        rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_of_le_one_left (abs_nonneg _) hc1
      obtain ⟨k1, k2⟩ := btw_key (c * w i) (w i) ρ hρ1.le hρ2.le
      refine ⟨ρ, k2.trans (max_le hcw le_rfl), k1.trans (le_of_eq ?_)⟩
      rw [show c * w i - w i = -(1 / ((r : ℝ) + 2)) * w i by rw [hc]; ring, abs_mul, abs_neg,
        abs_of_pos hε]
      ring
  choose q hq1 hq2 using hρ
  refine ⟨q, hq1, fun i => ?_⟩
  have hb : Tendsto (fun r : ℕ => |w i| / ((r : ℝ) + 2)) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℕ => ((r : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun r => norm_nonneg _) (fun r => by rw [Real.norm_eq_abs]; exact hq2 r i) hb

lemma comb_mem {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Set E) {m : ℕ} (w : Fin m → ℝ)
    (u : Fin m → E) (hu : ∀ i, u i ∈ V) (A : ℝ) (hA : 0 ≤ A) (hw : ∑ i, |w i| ≤ A) :
    ∑ i, w i • u i ∈ A • convexHull ℝ (V ∪ -V ∪ {0}) := by
  set K := convexHull ℝ (V ∪ -V ∪ {0}) with hKdef
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have h0 : (0 : E) ∈ K := subset_convexHull ℝ _ (Or.inr rfl)
  let su : Fin m → E := fun i => if 0 ≤ w i then u i else -u i
  have hsu : ∀ i, su i ∈ K := by
    intro i
    simp only [su]
    split_ifs
    · exact subset_convexHull ℝ _ (Or.inl (Or.inl (hu i)))
    · exact subset_convexHull ℝ _ (Or.inl (Or.inr (by simpa using hu i)))
  have e : ∀ i, w i • u i = |w i| • su i := by
    intro i
    simp only [su]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_smul, smul_neg, neg_neg]
  simp_rw [e]
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hz : ∀ i, |w i| = 0 := by
      intro i
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (w j))).1
        (le_antisymm (hA0 ▸ hw) (sum_nonneg fun j _ => abs_nonneg _)) i (mem_univ _)
      exact this
    simp only [hz, zero_smul, sum_const_zero]
    exact Set.mem_smul_set.2 ⟨0, h0, by simp⟩
  · set T : ℝ := ∑ i, |w i| / A with hT
    have hT0 : 0 ≤ T := sum_nonneg fun i _ => div_nonneg (abs_nonneg _) hApos.le
    have hT1 : T ≤ 1 := by rw [hT, ← sum_div, div_le_one hApos]; exact hw
    have hy : ∑ i, (|w i| / A) • su i ∈ K := by
      rcases eq_or_lt_of_le hT0 with hT00 | hTpos
      · have hz : ∀ i, |w i| / A = 0 := fun i =>
          (sum_eq_zero_iff_of_nonneg (fun j _ => div_nonneg (abs_nonneg (w j)) hApos.le)).1
            hT00.symm i (mem_univ _)
        simp only [hz, zero_smul, sum_const_zero]; exact h0
      · have hin : ∑ i, ((|w i| / A) / T) • su i ∈ K :=
          hK.sum_mem (fun i _ => div_nonneg (div_nonneg (abs_nonneg _) hApos.le) hT0)
            (by rw [← sum_div, ← hT, div_self hTpos.ne']) (fun i _ => hsu i)
        have := hK.smul_mem_of_zero_mem h0 hin ⟨hT0, hT1⟩
        rw [smul_sum] at this
        convert this using 2 with i
        rw [smul_smul, mul_div_cancel₀ _ hTpos.ne']
    have := Set.smul_mem_smul_set (a := A) hy
    rw [smul_sum] at this
    convert this using 2 with i
    rw [smul_smul, mul_div_cancel₀ _ hApos.ne']

lemma sup_pm {Z : Type*} (D : Set (Z → ℝ)) (hD : D.Nonempty) (a : (Z → ℝ) → ℝ)
    (ha : ∀ f, a (-f) = -a f) (hb : ∃ C, ∀ f ∈ D, |a f| ≤ C) :
    sSup (a '' (D ∪ (fun f => -f) '' D)) = ⨆ f : D, |a f| := by
  obtain ⟨C, hC⟩ := hb
  have : Nonempty D := hD.to_subtype
  have hbddD : BddAbove (Set.range fun f : D => |a f|) :=
    ⟨C, by rintro _ ⟨f, rfl⟩; exact hC f f.2⟩
  have hbddI : BddAbove (a '' (D ∪ (fun f => -f) '' D)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨f, hf | ⟨f', hf', rfl⟩, rfl⟩
    · exact (le_abs_self _).trans (hC f hf)
    · rw [ha]; exact (neg_le_abs _).trans (hC f' hf')
  obtain ⟨f0, hf0⟩ := hD
  refine le_antisymm (csSup_le ⟨a f0, f0, Or.inl hf0, rfl⟩ ?_) (ciSup_le fun f => ?_)
  · rintro _ ⟨f, hf | ⟨f', hf', rfl⟩, rfl⟩
    · exact (le_abs_self _).trans (le_ciSup hbddD ⟨f, hf⟩)
    · rw [ha]; exact (neg_le_abs _).trans (le_ciSup hbddD ⟨f', hf'⟩)
  · rw [abs_le']
    constructor
    · exact le_csSup hbddI ⟨f, Or.inl f.2, rfl⟩
    · rw [← ha]; exact le_csSup hbddI ⟨-f, Or.inr ⟨f, f.2, rfl⟩, rfl⟩

end KPT13OAux

namespace KPT13OAux

lemma toReal_le_integral {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (s : Set S) (hs : MeasurableSet s) (f : S → ℝ) (hf : Integrable f P)
    (h : ∀ x, s.indicator 1 x ≤ f x) : (P s).toReal ≤ ∫ x, f x ∂P := by
  rw [← measureReal_def, ← integral_indicator_one hs]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hs) hf h

lemma lin_bd {m : ℕ} (c v : Fin m → ℝ) (B : ℝ) (hv : ∀ i, |v i| ≤ B) :
    |(1 / (m : ℝ)) * ∑ i, c i * v i| ≤ (1 / (m : ℝ)) * ∑ i, |c i| * B := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
    (by positivity)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

lemma rad_abs_le {Z : Type} (m : ℕ) (hm : 0 < m) (X : Fin m → Z) (D : Set (Z → ℝ))
    (hD : D.Nonempty) (B : ℝ) (hb : ∀ f ∈ D, ∀ i, |f (X i)| ≤ B) :
    (2 ^ m : ℝ)⁻¹ * ∑ σ : Fin m → Bool,
        ⨆ f : D, |(1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (X i)| ≤
      Real.sqrt (Real.pi / 2) * ∫ g, ⨆ f : D, |(1 / (m : ℝ)) * ∑ i, g i * (f : Z → ℝ) (X i)|
        ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  set D2 : Set (Z → ℝ) := D ∪ (fun f => -f) '' D with hD2def
  have hD2 : D2.Nonempty := hD.mono Set.subset_union_left
  have hb2 : ∃ B : ℝ, ∀ f ∈ D2, ∀ i, |f (X i)| ≤ B := ⟨B, by
    rintro f (hf | ⟨f', hf', rfl⟩) i
    · exact hb f hf i
    · simp only [Pi.neg_apply, abs_neg]; exact hb f' hf' i⟩
  have hK := FoundationsML.MultiClass.empirical_rademacher_le_sqrt_pi_div_two_gaussian_bounded_class
    m hm X D2 hD2 hb2
  have hneg : ∀ (c : Fin m → ℝ) (f : Z → ℝ), (1 / (m : ℝ)) * ∑ i, c i * (-f) (X i) =
      -((1 / (m : ℝ)) * ∑ i, c i * f (X i)) := fun c f => by
    simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]
  have e1 : FoundationsML.MultiClass.EmpiricalRademacherComplexity D2 X =
      (2 ^ m : ℝ)⁻¹ * ∑ σ : Fin m → Bool,
        ⨆ f : D, |(1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (X i)| := by
    unfold FoundationsML.MultiClass.EmpiricalRademacherComplexity
    rw [one_div]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    exact sup_pm D hD _ (hneg _) ⟨_, fun f hf => lin_bd _ _ B (fun i => hb f hf i)⟩
  have e2 : ∀ g : Fin m → ℝ, (⨆ f : D2, (1 / (m : ℝ)) * ∑ i, g i * (f : Z → ℝ) (X i)) =
      ⨆ f : D, |(1 / (m : ℝ)) * ∑ i, g i * (f : Z → ℝ) (X i)| := by
    intro g
    exact (sSup_image' (s := D2) (f := fun f : Z → ℝ => (1 / (m : ℝ)) * ∑ i, g i * f (X i))).symm.trans
      (sup_pm D hD _ (hneg _) ⟨_, fun f hf => lin_bd _ _ B (fun i => hb f hf i)⟩)
  rw [e1] at hK
  simp_rw [e2] at hK
  exact hK

end KPT13OAux

open KPT13OAux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (σ : ℕ → ℝ → ℝ) (Lσ A : ℕ → ℝ) (hLσ : ∀ j, 0 ≤ Lσ j) (hA : ∀ j, 0 ≤ A j)
    (hodd : ∀ j u, σ j (-u) = -σ j u) (hσL : ∀ j u v, |σ j u - σ j v| ≤ Lσ j * |u - v|)
    (Hf : ℕ → Set (S → ℝ)) (hHf0 : Hf 0 = Set.range H)
    (hHf : ∀ j, Hf (j + 1) = {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        ∑ i, |w i| ≤ A (j + 1) ∧ (∀ i, h i ∈ Hf j) ∧
          f = fun x => σ (j + 1) (∑ i, w i * h i x)} ∪ Hf j)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x)
    (l n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Gn : ℝ := ∫ Z, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f ∈ Hf l,
        (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 / δ) +
          2 * Real.sqrt (2 * Real.pi) * L / δ *
            (∏ j ∈ range l, (Lσ (j + 1) * A (j + 1) + 1)) * Gn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + (t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by
  intro Gn
  have hσ0 : ∀ j, σ j 0 = 0 := fun j => by
    have := hodd j 0; rw [neg_zero] at this; linarith
  obtain ⟨B, hB⟩ := hHb
  set B0 : ℝ := max B 0 with hB0def
  have hB0 : 0 ≤ B0 := le_max_right _ _
  have hBB : ∀ j x, |H j x| ≤ B0 := fun j x => (hB j x).trans (le_max_left _ _)
  have hσc : ∀ j, Continuous (σ j) := fun j =>
    (LipschitzWith.of_dist_le_mul (K := ⟨Lσ j, hLσ j⟩) fun x y => by
      rw [Real.dist_eq, Real.dist_eq]; exact hσL j x y).continuous
  -- bounds and measurability of the network classes
  set K : ℕ → ℝ := fun j => ∏ i ∈ range j, (Lσ (i + 1) * A (i + 1) + 1) with hKdef
  have hKs : ∀ j, K (j + 1) = K j * (Lσ (j + 1) * A (j + 1) + 1) := fun j => by
    simp only [hKdef, prod_range_succ]
  have hK1 : ∀ j, 1 ≤ K j := by
    intro j; induction j with
    | zero => simp [hKdef]
    | succ j ih =>
      rw [hKs]; have := mul_nonneg (hLσ (j + 1)) (hA (j + 1)); nlinarith
  have hHfm : ∀ j, ∀ f ∈ Hf j, Measurable f ∧ ∀ x, |f x| ≤ B0 * K j := by
    intro j
    induction j with
    | zero =>
      rw [hHf0]; rintro _ ⟨i, rfl⟩
      exact ⟨hHm i, fun x => by simp only [hKdef, range_zero, prod_empty, mul_one]; exact hBB i x⟩
    | succ j ih =>
      rw [hHf j]
      have hKj := hK1 j
      have hBK : 0 ≤ B0 * K j := mul_nonneg hB0 (zero_le_one.trans hKj)
      have hLA := mul_nonneg (hLσ (j + 1)) (hA (j + 1))
      rintro f (⟨m, w, h, hw, hh, rfl⟩ | hf)
      · refine ⟨(hσc _).measurable.comp (Finset.measurable_sum _ fun i _ =>
          measurable_const.mul (ih _ (hh i)).1), fun x => ?_⟩
        have h1 := hσL (j + 1) (∑ i, w i * h i x) 0
        rw [hσ0, sub_zero, sub_zero] at h1
        have h2 : |∑ i, w i * h i x| ≤ A (j + 1) * (B0 * K j) := by
          calc |∑ i, w i * h i x| ≤ ∑ i, |w i| * (B0 * K j) :=
                (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((ih _ (hh i)).2 x) (abs_nonneg _))
            _ = (∑ i, |w i|) * (B0 * K j) := by rw [sum_mul]
            _ ≤ A (j + 1) * (B0 * K j) := mul_le_mul_of_nonneg_right hw hBK
        rw [hKs]
        calc |σ (j + 1) (∑ i, w i * h i x)| ≤ Lσ (j + 1) * |∑ i, w i * h i x| := h1
          _ ≤ Lσ (j + 1) * (A (j + 1) * (B0 * K j)) := mul_le_mul_of_nonneg_left h2 (hLσ _)
          _ ≤ B0 * (K j * (Lσ (j + 1) * A (j + 1) + 1)) := by nlinarith
      · obtain ⟨hm, hb⟩ := ih f hf
        refine ⟨hm, fun x => (hb x).trans ?_⟩
        rw [hKs]; nlinarith [mul_nonneg hBK hLA]
  -- the countable dense subclass of networks with rational weights
  let D : ℕ → Set (S → ℝ) := fun l => Nat.rec (motive := fun _ => Set (S → ℝ)) (Set.range H)
    (fun j Dj => {f | ∃ (m : ℕ) (q : Fin m → ℚ) (h : Fin m → S → ℝ),
        ∑ i, |(q i : ℝ)| ≤ A (j + 1) ∧ (∀ i, h i ∈ Dj) ∧
          f = fun x => σ (j + 1) (∑ i, (q i : ℝ) * h i x)} ∪ Dj) l
  have hD0 : D 0 = Set.range H := rfl
  have hDs : ∀ j, D (j + 1) = {f | ∃ (m : ℕ) (q : Fin m → ℚ) (h : Fin m → S → ℝ),
        ∑ i, |(q i : ℝ)| ≤ A (j + 1) ∧ (∀ i, h i ∈ D j) ∧
          f = fun x => σ (j + 1) (∑ i, (q i : ℝ) * h i x)} ∪ D j := fun j => rfl
  have hDsub : ∀ j, D j ⊆ Hf j := by
    intro j; induction j with
    | zero => rw [hD0, hHf0]
    | succ j ih =>
      rw [hDs, hHf]
      rintro f (⟨m, q, h, hq, hh, rfl⟩ | hf)
      · exact Or.inl ⟨m, fun i => q i, h, hq, fun i => ih (hh i), rfl⟩
      · exact Or.inr (ih hf)
  have hDc : ∀ j, (D j).Countable := by
    intro j; induction j with
    | zero => rw [hD0]; exact Set.countable_range H
    | succ j ih =>
      rw [hDs]
      refine Set.Countable.union ?_ ih
      have := ih.to_subtype
      let F : (Σ m : ℕ, (Fin m → ℚ) × (Fin m → D j)) → (S → ℝ) := fun p x =>
        σ (j + 1) (∑ i, (p.2.1 i : ℝ) * (p.2.2 i : S → ℝ) x)
      refine (Set.countable_range F).mono ?_
      rintro f ⟨m, q, h, -, hh, rfl⟩
      exact ⟨⟨m, q, fun i => ⟨h i, hh i⟩⟩, rfl⟩
  have hDmono : ∀ j, D 0 ⊆ D j := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (by rw [hDs]; exact Set.subset_union_right)
  have happrox : ∀ j, ∀ f ∈ Hf j, ∃ s : ℕ → S → ℝ, (∀ N, s N ∈ D j) ∧
      ∀ x, Tendsto (fun N => s N x) atTop (𝓝 (f x)) := by
    intro j; induction j with
    | zero =>
      intro f hf; rw [hHf0] at hf
      exact ⟨fun _ => f, fun _ => by rw [hD0]; exact hf, fun x => tendsto_const_nhds⟩
    | succ j ih =>
      intro f hf
      rw [hHf] at hf
      rcases hf with ⟨m, w, h, hw, hh, rfl⟩ | hf
      · choose s hsD hslim using fun i => ih (h i) (hh i)
        obtain ⟨q, hq, hqlim⟩ := rat_approx_abs w
        refine ⟨fun N x => σ (j + 1) (∑ i, (q N i : ℝ) * s i N x), fun N => ?_, fun x => ?_⟩
        · rw [hDs]
          exact Or.inl ⟨m, q N, fun i => s i N, (sum_le_sum fun i _ => hq N i).trans hw,
            fun i => hsD i N, rfl⟩
        · exact ((hσc _).tendsto _).comp
            (tendsto_finsetSum _ fun i _ => (hqlim i).mul (hslim i x))
      · obtain ⟨s, hsD, hslim⟩ := ih f hf
        exact ⟨s, fun N => by rw [hDs]; exact Or.inr (hsD N), hslim⟩
  -- restrictions to the sample
  let V : (Fin n → S × Bool) → ℕ → Set (Fin n → ℝ) := fun Z l =>
    Nat.rec (motive := fun _ => Set (Fin n → ℝ)) (Set.range fun j : ι => fun i => H j (Z i).1)
      (fun j Vj => (fun v : Fin n → ℝ => fun i => σ (j + 1) (v i)) ''
        (A (j + 1) • convexHull ℝ (Vj ∪ -Vj ∪ {0})) ∪ Vj) l
  have hVs : ∀ Z j, V Z (j + 1) = (fun v : Fin n → ℝ => fun i => σ (j + 1) (v i)) ''
      (A (j + 1) • convexHull ℝ (V Z j ∪ -V Z j ∪ {0})) ∪ V Z j := fun Z j => rfl
  have hV0b : ∀ Z, Bornology.IsBounded (V Z 0) := by
    intro Z
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (pi_norm_le_iff_of_nonneg hB0).2 fun i => by rw [Real.norm_eq_abs]; exact hBB j _
  have hVb : ∀ Z j, Bornology.IsBounded (V Z j) := by
    intro Z j; induction j with
    | zero => exact hV0b Z
    | succ j ih =>
      rw [hVs]
      exact (comp_bounded ((isBounded_convexHull.2 ((ih.union ih.neg).union
        Bornology.isBounded_singleton)).smul₀ _) (σ (j + 1)) (Lσ (j + 1)) (hLσ _) (hσ0 _)
        (hσL _)).union ih
  have hvec : ∀ Z j, ∀ f ∈ Hf j, (fun i => f (Z i).1) ∈ V Z j := by
    intro Z j; induction j with
    | zero => intro f hf; rw [hHf0] at hf; obtain ⟨i, rfl⟩ := hf; exact ⟨i, rfl⟩
    | succ j ih =>
      intro f hf
      rw [hHf] at hf
      rw [hVs]
      rcases hf with ⟨m, w, h, hw, hh, rfl⟩ | hf
      · refine Or.inl ⟨∑ k, w k • (fun i => h k (Z i).1),
          comb_mem _ w _ (fun k => ih _ (hh k)) _ (hA _) hw, ?_⟩
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      · exact Or.inr (ih f hf)
  -- Gaussian complexity of the dense subclass
  set Pr : ℝ := ∏ j ∈ range l, (Lσ (j + 1) * A (j + 1) + 1) with hPrdef
  have hPr0 : 0 ≤ Pr := prod_nonneg fun j _ => by
    have := hLσ (j + 1); have := hA (j + 1); positivity
  have hDne : (D l).Nonempty := ⟨_, hDmono l ⟨Classical.arbitrary ι, rfl⟩⟩
  have : Nonempty (D l) := hDne.to_subtype
  have : Countable (D l) := (hDc l).to_subtype
  have hgauss : ∀ Z : Fin n → S × Bool,
      ∫ g, ⨆ d : D l, |(1 / (n : ℝ)) * ∑ i, g i * (d : S → ℝ) (Z i).1|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      Pr * ∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    intro Z
    have h1 : ∫ g, ⨆ d : D l, |(1 / (n : ℝ)) * ∑ i, g i * (d : S → ℝ) (Z i).1|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤ ∫ g, G n (V Z l) g ∂(γn n) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun g => Real.iSup_nonneg fun _ => abs_nonneg _)
        (G_integrable (hVb Z l)) (ae_of_all _ fun g => ciSup_le fun d => ?_)
      exact le_G (hVb Z l) g (hvec Z l d (hDsub l d.2))
    have h2 := FoundationsML.MultiClass.neural_network_gaussian_complexity_recursion_odd_bounded_sup
      n hn σ Lσ A hLσ hA hodd hσL (V Z) (hV0b Z) (hVs Z) l
    have h3 : ∫ g, (⨆ v : V Z 0, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
        ∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1|
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
      congr 1; funext g
      exact iSup_range' (fun v : Fin n → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * v i|)
        (fun j : ι => fun i => H j (Z i).1)
    rw [h3] at h2
    exact h1.trans h2
  have hGint : Integrable (fun Z : Fin n → S × Bool => ∫ g, ⨆ j : ι,
      |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1| ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1))
      (Measure.pi fun _ : Fin n => P) := by
    have hFm : Measurable (fun p : (Fin n → S × Bool) × (Fin n → ℝ) =>
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, p.2 i * H j (p.1 i).1|) := by
      refine Measurable.iSup fun j => ?_
      have := hHm j
      fun_prop
    have hsm := hFm.stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    have hbound : Integrable (fun g : Fin n → ℝ => (1 / (n : ℝ)) * B0 * ∑ i, |g i|)
        (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
      (integrable_finsetSum univ fun i _ => (coord_integrable n i).abs).const_mul _
    refine Integrable.of_bound hsm.aestronglyMeasurable
      (∫ g, (1 / (n : ℝ)) * B0 * ∑ i, |g i| ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1))
      (ae_of_all _ fun Z => ?_)
    rw [Real.norm_eq_abs]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun g => abs_nonneg _) hbound (ae_of_all _ fun g => ?_))
    dsimp only
    rw [abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
    refine ciSup_le fun j => ?_
    refine (lin_bd g (fun i => H j (Z i).1) B0 fun i => hBB j _).trans (le_of_eq ?_)
    rw [← sum_mul]; ring
  have hGn0 : 0 ≤ Gn := integral_nonneg fun Z => integral_nonneg fun g =>
    Real.iSup_nonneg fun _ => abs_nonneg _
  have hφ0 : ∀ x, 0 ≤ φ x := fun x =>
    (Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (hind x)
  have hφ1 : ∀ x ≤ 0, 1 ≤ φ x := fun x hx => by
    have := hind x; rwa [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx)] at this
  have hc : ∀ k : ℕ, (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := fun k => by positivity
  have hlip' : ∀ (k : ℕ) (x y : ℝ), |min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1 -
      min (φ (y / (2⁻¹ : ℝ) ^ (k + 1))) 1| ≤ L * 2 ^ (k + 1) * |x - y| := by
    intro k x y
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    refine max_le ((hlip _ _).trans (le_of_eq ?_)) (by positivity)
    rw [inv_pow, div_inv_eq_mul, div_inv_eq_mul, ← sub_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]; ring
  have hind' : ∀ (k : ℕ) (x : ℝ), Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤
      min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1 := by
    intro k x
    by_cases hx : x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx),
        min_eq_right (hφ1 _ (div_nonpos_of_nonpos_of_nonneg hx (hc k).le))]
      simp
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hx)]
      exact le_min (hφ0 _) zero_le_one
  have hL' : ∀ k : ℕ, 0 ≤ L * 2 ^ (k + 1) := fun k => by positivity
  set ψ : ℕ → ℝ → ℝ := fun k x => min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1 with hψdef
  have hψ01 : ∀ k x, ψ k x ∈ Set.Icc (0 : ℝ) 1 := fun k x =>
    ⟨le_min (hφ0 _) zero_le_one, min_le_right _ _⟩
  have hψc : ∀ k, Continuous (ψ k) := fun k =>
    (LipschitzWith.of_dist_le_mul (K := ⟨L * 2 ^ (k + 1), hL' k⟩) fun x y => by
      rw [Real.dist_eq, Real.dist_eq]; exact hlip' k x y).continuous
  have hψb : ∀ k x, |ψ k x| ≤ 1 := fun k x =>
    abs_le.2 ⟨by linarith [(hψ01 k x).1], (hψ01 k x).2⟩
  have hy : Measurable fun z : S × Bool => (if z.2 then (1 : ℝ) else -1) :=
    (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else -1)).comp measurable_snd
  have hL' : ∀ k : ℕ, 0 ≤ L * 2 ^ (k + 1) := fun k => by positivity
  -- uniform deviation for the countable labelled class
  let G' : D l → S × Bool → ℝ := fun d z => (if z.2 then (1 : ℝ) else -1) * (d : S → ℝ) z.1
  have hG'm : ∀ d, Measurable (G' d) := fun d =>
    hy.mul ((hHfm l d (hDsub l d.2)).1.comp measurable_fst)
  have hG'b : ∀ d z, |G' d z| ≤ B0 * K l := by
    intro d z
    have h1 : |G' d z| = |(d : S → ℝ) z.1| := by
      simp only [G', abs_mul]; split_ifs <;> simp
    rw [h1]; exact (hHfm l d (hDsub l d.2)).2 _
  have hU := FoundationsML.MultiClass.uniform_deviation_lipschitz_cost_family P G' hG'm
    ⟨B0 * K l, hG'b⟩ ψ (fun k => L * 2 ^ (k + 1)) hL' hψ01 hlip' n hn t ht
  dsimp only at hU
  have hflip : ∀ Z : Fin n → S × Bool, ∑ σ : Fin n → Bool, ⨆ d : D l,
      |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * G' d (Z i)| =
      ∑ σ : Fin n → Bool, ⨆ d : D l,
      |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (d : S → ℝ) (Z i).1| := by
    intro Z
    calc _ = ∑ σ : Fin n → Bool, (fun σ : Fin n → Bool => ⨆ d : D l,
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (d : S → ℝ) (Z i).1|)
          (fun i => if (Z i).2 then σ i else !σ i) := by
          refine sum_congr rfl fun σ _ => ?_
          dsimp only
          refine iSup_congr fun d => ?_
          congr 2
          refine sum_congr rfl fun i _ => ?_
          simp only [G']
          rw [← mul_assoc, sign_flip]
      _ = _ := sum_flip (fun i => (Z i).2) (fun σ : Fin n → Bool => ⨆ d : D l,
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (d : S → ℝ) (Z i).1|)
  set C : ℝ := Pr * Gn with hCdef
  have hC0 : 0 ≤ C := mul_nonneg hPr0 hGn0
  have hRnle : (∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool, ⨆ d : D l,
      |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * G' d (Z i)|
      ∂(Measure.pi fun _ : Fin n => P)) ≤ Real.sqrt (Real.pi / 2) * C := by
    have hrhs : ∫ Z, Real.sqrt (Real.pi / 2) * (Pr * ∫ g, ⨆ j : ι,
        |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1| ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1))
        ∂(Measure.pi fun _ : Fin n => P) = Real.sqrt (Real.pi / 2) * C := by
      rw [integral_const_mul, integral_const_mul]
    rw [← hrhs]
    refine integral_mono_of_nonneg (ae_of_all _ fun Z => mul_nonneg (by positivity)
      (sum_nonneg fun σ _ => Real.iSup_nonneg fun _ => abs_nonneg _))
      ((hGint.const_mul _).const_mul _) (ae_of_all _ fun Z => ?_)
    dsimp only
    rw [hflip Z]
    refine (rad_abs_le n hn (fun i => (Z i).1) (D l) hDne (B0 * K l)
      fun f hf i => (hHfm l f (hDsub l hf)).2 _).trans ?_
    exact mul_le_mul_of_nonneg_left (hgauss Z) (Real.sqrt_nonneg _)
  have hsq : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
    rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  refine (measure_mono ?_).trans hU
  rintro Z ⟨f, hfH, hf⟩
  by_contra hE
  have hE' : ∀ (d : D l) (k : ℕ), ∫ z, ψ k (G' d z) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ k (G' d (Z i)) + 2 * (L * 2 ^ (k + 1)) *
        (∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool, ⨆ d : D l,
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * G' d (Z i)|
          ∂(Measure.pi fun _ : Fin n => P)) +
        Real.sqrt (Real.log (k + 1) / n) + t / Real.sqrt n :=
    fun d k => not_lt.1 fun h => hE ⟨d, k, h⟩
  set c : ℕ → ℝ := fun k => Real.sqrt (2 * Real.pi) * (L * 2 ^ (k + 1)) * C +
    Real.sqrt (Real.log (k + 1) / n) + t / Real.sqrt n with hcdef
  have hQd : ∀ d ∈ D l, ∀ k, ∫ z, ψ k ((if z.2 then (1 : ℝ) else -1) * d z.1) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ k ((if (Z i).2 then (1 : ℝ) else -1) * d (Z i).1) + c k := by
    intro d hd k
    have h1 := hE' ⟨d, hd⟩ k
    have h2 := mul_le_mul_of_nonneg_left hRnle (show 0 ≤ 2 * (L * 2 ^ (k + 1)) by
      have := hL' k; positivity)
    have h3 : 2 * (L * 2 ^ (k + 1)) * (Real.sqrt (Real.pi / 2) * C) =
        Real.sqrt (2 * Real.pi) * (L * 2 ^ (k + 1)) * C := by rw [hsq]; ring
    simp only [hcdef]
    exact h1.trans (by linarith)
  obtain ⟨s, hsD, hslim⟩ := happrox l f hfH
  have hQC : ∀ k, ∫ z, ψ k ((if z.2 then (1 : ℝ) else -1) * f z.1) ∂P ≤
      (1 / (n : ℝ)) * ∑ i, ψ k ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1) + c k :=
    fun k => lim_Q P Z (ψ k) (hψc k) (hψb k) (c k) s f
      (fun N => (hHfm l _ (hDsub l (hsD N))).1) hslim fun N => hQd (s N) (hsD N) k
  have hfm : Measurable f := (hHfm l f hfH).1
  have hp : ∀ k, (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal ≤
      (1 / (n : ℝ)) * ∑ i, ψ k ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1) + c k := by
    intro k
    refine (toReal_le_integral P _ (measurableSet_le (hy.mul (hfm.comp measurable_fst))
      measurable_const) (fun z => ψ k ((if z.2 then (1 : ℝ) else -1) * f z.1)) ?_ ?_).trans
      (hQC k)
    · exact Integrable.of_bound ((hψc k).measurable.comp
        (hy.mul (hfm.comp measurable_fst))).aestronglyMeasurable 1
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hψb k _)
    · intro z
      have := hind' k ((if z.2 then (1 : ℝ) else -1) * f z.1)
      have e : Set.indicator {z : S × Bool | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0} (1 : S × Bool → ℝ) z =
          Set.indicator (Set.Iic (0 : ℝ)) 1 ((if z.2 then (1 : ℝ) else -1) * f z.1) := by
        by_cases h : (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0
        · rw [Set.indicator_of_mem (show z ∈ {z : S × Bool |
            (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0} from h),
            Set.indicator_of_mem (Set.mem_Iic.2 h)]
          rfl
        · rw [Set.indicator_of_notMem (show z ∉ {z : S × Bool |
            (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0} from h),
            Set.indicator_of_notMem (fun h' => h (Set.mem_Iic.1 h'))]
      exact (le_of_eq e).trans this
  simp_rw [show ∀ x : ℝ, 2 * Real.sqrt (2 * Real.pi) * L / x * Pr * Gn =
      2 * Real.sqrt (2 * Real.pi) * L / x * C from fun x => by rw [hCdef]; ring] at hf
  have hst := step hn φ hφa hφ0 hφ1 L (Real.sqrt (2 * Real.pi)) C hL (Real.sqrt_nonneg _) hC0
    (fun i => (if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1) _ _ hf
  have hle : (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal - t / Real.sqrt n ≤
      ⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, min (φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 /
        (2⁻¹ : ℝ) ^ (k + 1))) 1 + Real.sqrt (2 * Real.pi) * (L * 2 ^ (k + 1)) * C +
        Real.sqrt (Real.log (k + 1) / n)) := by
    refine le_ciInf fun k => ?_
    have h1 : (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal ≤
        (1 / (n : ℝ)) * ∑ i, min (φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 /
          (2⁻¹ : ℝ) ^ (k + 1))) 1 + (Real.sqrt (2 * Real.pi) * (L * 2 ^ (k + 1)) * C +
          Real.sqrt (Real.log (k + 1) / n) + t / Real.sqrt n) := hp k
    linarith
  have h2 : t / Real.sqrt n ≤ (t + 2) / Real.sqrt n :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  simp only [gt_iff_lt] at hst
  linarith

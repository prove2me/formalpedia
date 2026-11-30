-- Prove2me | solution 1 for FoundationsML.MultiClass.multilayer_perceptron_gaussian_complexity_recursion_bounded_sup
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:43:58.227616+00:00
-- url     : https://prove2.me/submissions/72481baf-7411-4153-b080-f6f084bc34d1

import Mathlib
import Theorems.hex_28.hex_64.Thm_FoundationsML_MultiClass_gaussian_complexity_lipschitz_composition_bound
import Theorems.hex_20.hex_9b.Thm_FoundationsML_MultiClass_gaussian_complexity_odd_lipschitz_composition_bound

open MeasureTheory ProbabilityTheory Finset
open scoped Pointwise

namespace T13MAux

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

lemma G_union {n : ℕ} {V V' : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V)
    (hV' : Bornology.IsBounded V') (g : Fin n → ℝ) : G n (V ∪ V') g ≤ G n V g + G n V' g := by
  refine G_le g (add_nonneg (G_nonneg _ _ _) (G_nonneg _ _ _)) fun v hv => ?_
  rcases hv with hv | hv
  · have := le_G hV g hv; have := G_nonneg n V' g; linarith
  · have := le_G hV' g hv; have := G_nonneg n V g; linarith

lemma G_smul {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) {a : ℝ} (ha : 0 ≤ a)
    (g : Fin n → ℝ) : G n (a • V) g = a * G n V g := by
  have hV' : Bornology.IsBounded (a • V) := hV.smul₀ a
  apply le_antisymm
  · refine G_le g (mul_nonneg ha (G_nonneg _ _ _)) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [W_smul n g v ha]; exact mul_le_mul_of_nonneg_left (le_G hV g hv) ha
  · rcases ha.eq_or_lt with rfl | ha'
    · simp [G_nonneg]
    · rw [← le_div_iff₀' ha']
      refine G_le g (div_nonneg (G_nonneg _ _ _) ha'.le) fun v hv => ?_
      rw [le_div_iff₀' ha', ← W_smul n g v ha]
      exact le_G hV' g (Set.smul_mem_smul_set hv)

lemma G_hull {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) (g : Fin n → ℝ) :
    G n (convexHull ℝ (V ∪ -V ∪ {0})) g = G n V g := by
  have hb : Bornology.IsBounded (V ∪ -V ∪ {0}) :=
    (hV.union hV.neg).union Bornology.isBounded_singleton
  have hhull : Bornology.IsBounded (convexHull ℝ (V ∪ -V ∪ {0})) := isBounded_convexHull.2 hb
  apply le_antisymm
  · refine G_le g (G_nonneg _ _ _) fun w hw => ?_
    have hconv : Convex ℝ {w : Fin n → ℝ | W n g w ≤ G n V g} := by
      simpa using (W_convex n g).convex_le (G n V g)
    have hsub : V ∪ -V ∪ {0} ⊆ {w : Fin n → ℝ | W n g w ≤ G n V g} := by
      rintro v ((hv | hv) | hv)
      · exact le_G hV g hv
      · show W n g v ≤ G n V g
        rw [← neg_neg v, W_neg]; exact le_G hV g hv
      · rw [Set.mem_singleton_iff] at hv; subst hv
        show W n g 0 ≤ G n V g
        rw [W_zero]; exact G_nonneg _ _ _
    exact convexHull_min hsub hconv hw
  · exact G_mono hhull (fun v hv => subset_convexHull ℝ _ (Or.inl (Or.inl hv))) g

lemma W_continuous (n : ℕ) (g : Fin n → ℝ) : Continuous (fun v : Fin n → ℝ => W n g v) := by
  unfold W; fun_prop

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

lemma G_image {n : ℕ} (V : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → (Fin n → ℝ)) (g : Fin n → ℝ) :
    G n (φ '' V) g = ⨆ v : V, W n g (φ v) := by
  unfold G
  show sSup (Set.range _) = sSup (Set.range _)
  congr 1; ext x; simp

lemma G_comp {n : ℕ} (hn : 0 < n) {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V)
    (h0 : (0 : Fin n → ℝ) ∈ V) (σ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hσ0 : σ 0 = 0)
    (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|) :
    ∫ g, G n ((fun v : Fin n → ℝ => fun i => σ (v i)) '' V) g ∂(γn n) ≤
      2 * L * ∫ g, G n V g ∂(γn n) := by
  set φ : (Fin n → ℝ) → (Fin n → ℝ) := fun v i => σ (v i) with hφ
  have hσc : Continuous σ := by
    refine (LipschitzWith.of_le_add_mul' L fun u v => ?_).continuous
    have := hσL u v; rw [Real.dist_eq]
    have := le_abs_self (σ u - σ v); linarith
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  have hφV := comp_bounded hV σ L hL hσ0 hσL
  obtain ⟨R', hR'0, hR'⟩ := bound_of_bounded hφV
  obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
  haveI : Nonempty V := ⟨⟨0, h0⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq V
  -- finite truncations
  let f : (k : ℕ) → Option (Fin (k + 1)) → Fin n → ℝ := fun k t =>
    match t with
    | none => 0
    | some i => (u i : Fin n → ℝ)
  have hfV : ∀ k t, f k t ∈ V := by
    intro k t; cases t with
    | none => exact h0
    | some i => exact (u i).2
  let a : ℕ → (Fin n → ℝ) → ℝ := fun k g =>
    univ.sup' univ_nonempty (fun t : Option (Fin (k + 1)) => |(1 / (n : ℝ)) * ∑ i, g i * σ (f k t i)|)
  let b : ℕ → (Fin n → ℝ) → ℝ := fun k g =>
    univ.sup' univ_nonempty (fun t : Option (Fin (k + 1)) => |(1 / (n : ℝ)) * ∑ i, g i * f k t i|)
  have hKP : ∀ k, ∫ g, a k g ∂(γn n) ≤ 2 * L * ∫ g, b k g ∂(γn n) := fun k =>
    FoundationsML.MultiClass.gaussian_complexity_lipschitz_composition_bound (S := Fin n)
      (T := Option (Fin (k + 1))) n hn id (f k) none (fun i => rfl) σ L hL hσ0 hσL
  have hbG : ∀ k g, b k g ≤ G n V g := fun k g =>
    Finset.sup'_le _ _ fun t _ => le_G hV g (hfV k t)
  have hbcont : ∀ k, Continuous (b k) := fun k =>
    Continuous.finset_sup'_apply _ fun t _ => by fun_prop
  have hacont : ∀ k, Continuous (a k) := fun k =>
    Continuous.finset_sup'_apply _ fun t _ => by fun_prop
  have hbint : ∀ k, Integrable (b k) (γn n) := by
    intro k
    refine Integrable.mono' (G_integrable hV) (hbcont k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    have hb0 : 0 ≤ b k g := (abs_nonneg _).trans (Finset.le_sup' (fun t : Option (Fin (k + 1)) =>
      |(1 / (n : ℝ)) * ∑ i, g i * f k t i|) (mem_univ none))
    rw [Real.norm_eq_abs, abs_of_nonneg hb0]; exact hbG k g
  have hbI : ∀ k, ∫ g, b k g ∂(γn n) ≤ ∫ g, G n V g ∂(γn n) := fun k =>
    integral_mono (hbint k) (G_integrable hV) (hbG k)
  -- pointwise convergence of a k to G (φ '' V)
  have haG : ∀ k g, a k g ≤ G n (φ '' V) g := fun k g =>
    Finset.sup'_le _ _ fun t _ => le_G hφV g ⟨f k t, hfV k t, rfl⟩
  have ha0 : ∀ k g, 0 ≤ a k g := fun k g =>
    (abs_nonneg _).trans (Finset.le_sup' (fun t : Option (Fin (k + 1)) =>
      |(1 / (n : ℝ)) * ∑ i, g i * σ (f k t i)|) (mem_univ none))
  have hlim : ∀ g, Filter.Tendsto (fun k => a k g) Filter.atTop (nhds (G n (φ '' V) g)) := by
    intro g
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : G n (φ '' V) g - ε < G n (φ '' V) g := by linarith
    rw [G_image] at hlt
    obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup hlt
    -- open set near v
    have hopen : IsOpen {w : V | G n (φ '' V) g - ε < W n g (φ w)} :=
      isOpen_lt continuous_const ((W_continuous n g).comp (hφc.comp continuous_subtype_val))
    obtain ⟨m, hm⟩ := hu.exists_mem_open hopen ⟨v, by rw [G_image]; exact hv⟩
    refine ⟨m, fun k hk => ?_⟩
    have h1 : W n g (φ (u m)) ≤ a k g := by
      have := Finset.le_sup' (fun t : Option (Fin (k + 1)) => |(1 / (n : ℝ)) * ∑ i, g i * σ (f k t i)|)
        (mem_univ (some ⟨m, by omega⟩))
      exact this
    have h2 := haG k g
    have h3 : G n (φ '' V) g - ε < W n g (φ (u m)) := hm
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hconv : Filter.Tendsto (fun k => ∫ g, a k g ∂(γn n)) Filter.atTop
      (nhds (∫ g, G n (φ '' V) g ∂(γn n))) := by
    refine tendsto_integral_of_dominated_convergence (fun g => (1 / (n : ℝ)) * R' * ∑ i, |g i|)
      (fun k => (hacont k).aestronglyMeasurable)
      ((integrable_finsetSum univ fun i _ => (coord_integrable n i).abs).const_mul _)
      (fun k => Filter.Eventually.of_forall fun g => ?_) (Filter.Eventually.of_forall hlim)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 k g)]
    exact (haG k g).trans (G_bound hR'0 hR' g)
  refine le_of_tendsto' hconv fun k => (hKP k).trans ?_
  exact mul_le_mul_of_nonneg_left (hbI k) (by positivity)

lemma G_comp_odd {n : ℕ} (hn : 0 < n) {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V)
    (h0 : (0 : Fin n → ℝ) ∈ V) (σ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hodd : ∀ u, σ (-u) = -σ u)
    (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|) :
    ∫ g, G n ((fun v : Fin n → ℝ => fun i => σ (v i)) '' V) g ∂(γn n) ≤
      L * ∫ g, G n V g ∂(γn n) := by
  have hσ0 : σ 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  set φ : (Fin n → ℝ) → (Fin n → ℝ) := fun v i => σ (v i) with hφ
  have hσc : Continuous σ := by
    refine (LipschitzWith.of_le_add_mul' L fun u v => ?_).continuous
    have := hσL u v; rw [Real.dist_eq]
    have := le_abs_self (σ u - σ v); linarith
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  have hφV := comp_bounded hV σ L hL hσ0 hσL
  obtain ⟨R', hR'0, hR'⟩ := bound_of_bounded hφV
  obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
  haveI : Nonempty V := ⟨⟨0, h0⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq V
  -- finite truncations
  let f : (k : ℕ) → Option (Fin (k + 1)) → Fin n → ℝ := fun k t =>
    match t with
    | none => 0
    | some i => (u i : Fin n → ℝ)
  have hfV : ∀ k t, f k t ∈ V := by
    intro k t; cases t with
    | none => exact h0
    | some i => exact (u i).2
  let a : ℕ → (Fin n → ℝ) → ℝ := fun k g =>
    univ.sup' univ_nonempty (fun t : Option (Fin (k + 1)) => |(1 / (n : ℝ)) * ∑ i, g i * σ (f k t i)|)
  let b : ℕ → (Fin n → ℝ) → ℝ := fun k g =>
    univ.sup' univ_nonempty (fun t : Option (Fin (k + 1)) => |(1 / (n : ℝ)) * ∑ i, g i * f k t i|)
  have hKP : ∀ k, ∫ g, a k g ∂(γn n) ≤ L * ∫ g, b k g ∂(γn n) := fun k =>
    FoundationsML.MultiClass.gaussian_complexity_odd_lipschitz_composition_bound (S := Fin n)
      (T := Option (Fin (k + 1))) n hn id (f k) σ L hL hodd hσL
  have hbG : ∀ k g, b k g ≤ G n V g := fun k g =>
    Finset.sup'_le _ _ fun t _ => le_G hV g (hfV k t)
  have hbcont : ∀ k, Continuous (b k) := fun k =>
    Continuous.finset_sup'_apply _ fun t _ => by fun_prop
  have hacont : ∀ k, Continuous (a k) := fun k =>
    Continuous.finset_sup'_apply _ fun t _ => by fun_prop
  have hbint : ∀ k, Integrable (b k) (γn n) := by
    intro k
    refine Integrable.mono' (G_integrable hV) (hbcont k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    have hb0 : 0 ≤ b k g := (abs_nonneg _).trans (Finset.le_sup' (fun t : Option (Fin (k + 1)) =>
      |(1 / (n : ℝ)) * ∑ i, g i * f k t i|) (mem_univ none))
    rw [Real.norm_eq_abs, abs_of_nonneg hb0]; exact hbG k g
  have hbI : ∀ k, ∫ g, b k g ∂(γn n) ≤ ∫ g, G n V g ∂(γn n) := fun k =>
    integral_mono (hbint k) (G_integrable hV) (hbG k)
  -- pointwise convergence of a k to G (φ '' V)
  have haG : ∀ k g, a k g ≤ G n (φ '' V) g := fun k g =>
    Finset.sup'_le _ _ fun t _ => le_G hφV g ⟨f k t, hfV k t, rfl⟩
  have ha0 : ∀ k g, 0 ≤ a k g := fun k g =>
    (abs_nonneg _).trans (Finset.le_sup' (fun t : Option (Fin (k + 1)) =>
      |(1 / (n : ℝ)) * ∑ i, g i * σ (f k t i)|) (mem_univ none))
  have hlim : ∀ g, Filter.Tendsto (fun k => a k g) Filter.atTop (nhds (G n (φ '' V) g)) := by
    intro g
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : G n (φ '' V) g - ε < G n (φ '' V) g := by linarith
    rw [G_image] at hlt
    obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup hlt
    -- open set near v
    have hopen : IsOpen {w : V | G n (φ '' V) g - ε < W n g (φ w)} :=
      isOpen_lt continuous_const ((W_continuous n g).comp (hφc.comp continuous_subtype_val))
    obtain ⟨m, hm⟩ := hu.exists_mem_open hopen ⟨v, by rw [G_image]; exact hv⟩
    refine ⟨m, fun k hk => ?_⟩
    have h1 : W n g (φ (u m)) ≤ a k g := by
      have := Finset.le_sup' (fun t : Option (Fin (k + 1)) => |(1 / (n : ℝ)) * ∑ i, g i * σ (f k t i)|)
        (mem_univ (some ⟨m, by omega⟩))
      exact this
    have h2 := haG k g
    have h3 : G n (φ '' V) g - ε < W n g (φ (u m)) := hm
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hconv : Filter.Tendsto (fun k => ∫ g, a k g ∂(γn n)) Filter.atTop
      (nhds (∫ g, G n (φ '' V) g ∂(γn n))) := by
    refine tendsto_integral_of_dominated_convergence (fun g => (1 / (n : ℝ)) * R' * ∑ i, |g i|)
      (fun k => (hacont k).aestronglyMeasurable)
      ((integrable_finsetSum univ fun i _ => (coord_integrable n i).abs).const_mul _)
      (fun k => Filter.Eventually.of_forall fun g => ?_) (Filter.Eventually.of_forall hlim)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 k g)]
    exact (haG k g).trans (G_bound hR'0 hR' g)
  refine le_of_tendsto' hconv fun k => (hKP k).trans ?_
  exact mul_le_mul_of_nonneg_left (hbI k) hL

end T13MAux

open T13MAux in
theorem solution (n : ℕ) (hn : 0 < n) (σ : ℕ → ℝ → ℝ) (Lc A : ℕ → ℝ)
    (hL : ∀ j, 0 ≤ Lc j) (hA : ∀ j, 0 ≤ A j)
    (hσL : ∀ j u v, |σ j u - σ j v| ≤ Lc j * |u - v|)
    (H : ℕ → Set (Fin n → ℝ)) (hH0 : Bornology.IsBounded (H 0))
    (hrec : ∀ j, H (j + 1) =
      (fun v : Fin n → ℝ => fun i => σ (j + 1) (v i)) '' (A (j + 1) • convexHull ℝ (H j ∪ -H j ∪ {0})))
    (l : ℕ) :
    ((∀ j, σ j 0 = 0) →
      ∫ g, (⨆ v : H l, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
        (∏ j ∈ range l, (2 * Lc (j + 1) * A (j + 1))) *
          ∫ g, (⨆ v : H 0, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∧
    ((∀ j u, σ j (-u) = -σ j u) →
      ∫ g, (⨆ v : H l, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
        (∏ j ∈ range l, (Lc (j + 1) * A (j + 1))) *
          ∫ g, (⨆ v : H 0, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  have hK : ∀ j, Bornology.IsBounded (H j) →
      Bornology.IsBounded (A (j + 1) • convexHull ℝ (H j ∪ -H j ∪ {0})) := fun j hj =>
    (isBounded_convexHull.2 ((hj.union hj.neg).union Bornology.isBounded_singleton)).smul₀ _
  have hKint : ∀ j, Bornology.IsBounded (H j) →
      ∫ g, G n (A (j + 1) • convexHull ℝ (H j ∪ -H j ∪ {0})) g ∂(γn n) =
        A (j + 1) * ∫ g, G n (H j) g ∂(γn n) := by
    intro j hj
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have hhb : Bornology.IsBounded (convexHull ℝ (H j ∪ -H j ∪ {0})) :=
      isBounded_convexHull.2 ((hj.union hj.neg).union Bornology.isBounded_singleton)
    show G n _ g = A (j + 1) * G n (H j) g
    rw [G_smul hhb (hA _), G_hull hj]
  have h0K : ∀ j, (0 : Fin n → ℝ) ∈ A (j + 1) • convexHull ℝ (H j ∪ -H j ∪ {0}) := by
    intro j
    have : (0 : Fin n → ℝ) ∈ convexHull ℝ (H j ∪ -H j ∪ {0}) := subset_convexHull ℝ _ (Or.inr rfl)
    simpa using Set.smul_mem_smul_set (a := A (j + 1)) this
  -- generic induction given a one-layer bound
  have gen : ∀ (c : ℕ → ℝ), (∀ j, 0 ≤ c j) → (∀ j, σ j 0 = 0) →
      (∀ j, Bornology.IsBounded (H j) →
        ∫ g, G n (H (j + 1)) g ∂(γn n) ≤ c (j + 1) * ∫ g, G n (H j) g ∂(γn n)) →
      ∫ g, G n (H l) g ∂(γn n) ≤ (∏ j ∈ range l, c (j + 1)) * ∫ g, G n (H 0) g ∂(γn n) := by
    intro c hc hσ0 hone
    have hbdd : ∀ j, Bornology.IsBounded (H j) := by
      intro j; induction j with
      | zero => exact hH0
      | succ j ih =>
        rw [hrec j]
        exact comp_bounded (hK j ih) (σ (j + 1)) (Lc (j + 1)) (hL _) (hσ0 _) (hσL _)
    induction l with
    | zero => simp
    | succ l ih =>
      calc ∫ g, G n (H (l + 1)) g ∂(γn n) ≤ c (l + 1) * ∫ g, G n (H l) g ∂(γn n) := hone l (hbdd l)
        _ ≤ c (l + 1) * ((∏ j ∈ range l, c (j + 1)) * ∫ g, G n (H 0) g ∂(γn n)) :=
            mul_le_mul_of_nonneg_left ih (hc _)
        _ = _ := by rw [prod_range_succ]; ring
  refine ⟨fun hσ0 => ?_, fun hodd => ?_⟩
  · change ∫ g, G n (H l) g ∂(γn n) ≤ _ * ∫ g, G n (H 0) g ∂(γn n)
    refine gen (fun j => 2 * Lc j * A j) (fun j => by have := hL j; have := hA j; positivity) hσ0
      fun j hj => ?_
    rw [hrec j]
    have h2 := G_comp hn (hK j hj) (h0K j) (σ (j + 1)) (Lc (j + 1)) (hL _) (hσ0 _) (hσL _)
    rw [hKint j hj] at h2
    linarith
  · have hσ0 : ∀ j, σ j 0 = 0 := fun j => by have := hodd j 0; rw [neg_zero] at this; linarith
    change ∫ g, G n (H l) g ∂(γn n) ≤ _ * ∫ g, G n (H 0) g ∂(γn n)
    refine gen (fun j => Lc j * A j) (fun j => mul_nonneg (hL j) (hA j)) hσ0 fun j hj => ?_
    rw [hrec j]
    have h2 := G_comp_odd hn (hK j hj) (h0K j) (σ (j + 1)) (Lc (j + 1)) (hL _) (hodd _) (hσL _)
    rw [hKint j hj] at h2
    linarith

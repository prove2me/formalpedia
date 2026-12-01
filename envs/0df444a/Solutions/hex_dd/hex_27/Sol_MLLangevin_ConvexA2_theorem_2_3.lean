-- Prove2me | solution 1 for MLLangevin.ConvexA2.theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:42:21.742184+00:00
-- url     : https://prove2.me/submissions/da2cc8cc-f837-4cac-a07f-bf907d17c3d8

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_0f.hex_4c.Def_MLLangevin_ConvexA2_Setting
import Theorems.hex_68.hex_56.Thm_MLLangevin_ConvexA2_confluence_canonical
import Theorems.hex_d1.hex_10.Thm_MLLangevin_ConvexA2_brownian_grid_increments_iid
import Definitions.hex_5e.hex_09.Def_MLLangevin_ConvexA2_Multilevel
import Definitions.hex_cb.hex_39.Def_MLLangevin_ConvexA2_DriftNorms

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA2
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem measurable_splice {E : Type*} [MeasurableSpace E] (m : ℕ) :
    Measurable (fun p : (ℕ → E) × (ℕ → E) => splice m p.1 p.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  unfold splice
  split_ifs
  · exact (measurable_pi_apply k).comp measurable_fst
  · exact (measurable_pi_apply (k - m)).comp measurable_snd

theorem splice_law {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (m : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)).map
      (fun p => splice m p.1 p.2) = Measure.infinitePi fun _ : ℕ => μ := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_splice m) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hset : (fun p : (ℕ → E) × (ℕ → E) => splice m p.1 p.2) ⁻¹' (Set.pi (↑s) t)
      = (Set.pi (↑(s.filter (· < m))) t) ×ˢ
          (Set.pi (↑((s.filter (fun i => ¬ i < m)).image (· - m))) (fun j => t (j + m))) := by
    ext ⟨z, z'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
      Finset.mem_image, splice]
    constructor
    · intro H
      refine ⟨fun i ⟨his, him⟩ => by simpa [him] using H i his, ?_⟩
      rintro j ⟨i, ⟨his, him⟩, rfl⟩
      have := H i his
      rw [if_neg him] at this
      rwa [Nat.sub_add_cancel (not_lt.mp him)]
    · rintro ⟨H1, H2⟩ i his
      split_ifs with him
      · exact H1 i ⟨his, him⟩
      · have := H2 (i - m) ⟨i, ⟨his, him⟩, rfl⟩
        rwa [Nat.sub_add_cancel (not_lt.mp him)] at this
  rw [hset, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht _)]
  rw [Finset.prod_image]
  · rw [← Finset.prod_filter_mul_prod_filter_not s (· < m)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hi).2)]
  · intro i hi j hj hij
    have hi' := not_lt.mp (Finset.mem_filter.mp hi).2
    have hj' := not_lt.mp (Finset.mem_filter.mp hj).2
    simp only at hij
    omega

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

section splice
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

theorem lintegral_splice (m : ℕ) (F : (ℕ → E) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂(Measure.infinitePi fun _ : ℕ => μ)
      = ∫⁻ z, ∫⁻ z', F (splice m z z') ∂(Measure.infinitePi fun _ : ℕ => μ)
          ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  conv_lhs => rw [← splice_law μ m]
  rw [lintegral_map hF (measurable_splice m)]
  exact lintegral_prod _ (hF.comp (measurable_splice m)).aemeasurable

theorem integral_splice (m : ℕ) (F : (ℕ → E) → ℝ)
    (hF : Integrable F (Measure.infinitePi fun _ : ℕ => μ)) :
    ∫ z, F z ∂(Measure.infinitePi fun _ : ℕ => μ)
      = ∫ z, ∫ z', F (splice m z z') ∂(Measure.infinitePi fun _ : ℕ => μ)
          ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  have hF' := hF
  rw [← splice_law μ m] at hF'
  conv_lhs => rw [← splice_law μ m]
  rw [integral_map (measurable_splice m).aemeasurable hF'.aestronglyMeasurable]
  exact integral_prod _ (hF'.comp_measurable (measurable_splice m))

theorem shift_law (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun z k => z (k + m))
      = Measure.infinitePi fun _ : ℕ => μ := by
  have hmeas : Measurable (fun (z : ℕ → E) k => z (k + m)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  conv_lhs => rw [← splice_law μ m]
  rw [Measure.map_map hmeas (measurable_splice m)]
  have : (fun (z : ℕ → E) k => z (k + m)) ∘ (fun p : (ℕ → E) × (ℕ → E) => splice m p.1 p.2)
      = Prod.snd := by
    funext p; funext k; simp [splice]
  rw [this, Measure.map_snd_prod]; simp

theorem lintegral_eval_zero (G : E → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z', G (z' 0) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∫⁻ ξ, G ξ ∂μ := by
  rw [← lintegral_map hG (measurable_pi_apply 0), Measure.infinitePi_map_eval]

theorem integral_eval_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (hG : AEStronglyMeasurable G μ) :
    ∫ z', G (z' 0) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∫ ξ, G ξ ∂μ := by
  have hm := Measure.infinitePi_map_eval (fun _ : ℕ => μ) 0
  rw [← hm] at hG
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hG, hm]

end splice

section euler
variable {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)

@[simp] theorem eulerSeq_zero (x : SDEState d) (z : ℕ → SDEState d) :
    eulerSeq b σ h x z 0 = x := rfl

theorem eulerSeq_succ (x : SDEState d) (z : ℕ → SDEState d) (n : ℕ) :
    eulerSeq b σ h x z (n + 1) = eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • z n := rfl

theorem eulerSeq_congr (x : SDEState d) (z z' : ℕ → SDEState d) (n : ℕ)
    (hz : ∀ k < n, z k = z' k) : eulerSeq b σ h x z n = eulerSeq b σ h x z' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eulerSeq_succ, eulerSeq_succ, ih (fun k hk => hz k (by omega)), hz n (by omega)]

theorem eulerSeq_splice_le (x : SDEState d) (m : ℕ) (z z' : ℕ → SDEState d) (k : ℕ) (hk : k ≤ m) :
    eulerSeq b σ h x (splice m z z') k = eulerSeq b σ h x z k :=
  eulerSeq_congr b σ h x _ _ k (fun j hj => by simp [splice, show j < m by omega])

theorem eulerSeq_splice_add (x : SDEState d) (m : ℕ) (z z' : ℕ → SDEState d) (n : ℕ) :
    eulerSeq b σ h x (splice m z z') (m + n)
      = eulerSeq b σ h (eulerSeq b σ h x z m) z' n := by
  induction n with
  | zero => simpa using eulerSeq_splice_le b σ h x m z z' m le_rfl
  | succ n ih =>
    rw [← add_assoc, eulerSeq_succ, ih, eulerSeq_succ]
    congr 2
    simp [splice]

theorem measurable_eulerSeq (hb : Measurable b) (n : ℕ) :
    Measurable (fun p : SDEState d × (ℕ → SDEState d) => eulerSeq b σ h p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    simp only [eulerSeq_succ]
    exact (ih.add ((hb.comp ih).const_smul h)).add
      (((measurable_pi_apply n).comp measurable_snd).const_smul σ)

theorem measurable_eulerSeq_z (hb : Measurable b) (x : SDEState d) (n : ℕ) :
    Measurable (fun z : ℕ → SDEState d => eulerSeq b σ h x z n) :=
  (measurable_eulerSeq b σ h hb n).comp (measurable_const.prodMk measurable_id)

/-- One Euler drift step contracts: `|x + h b(x) − y − h b(y)|² ≤ (1 − 2αh + h²L²)|x − y|²`. -/
theorem drift_step_contract {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hh : 0 ≤ h) (x y : SDEState d) :
    ‖(x + h • b x) - (y + h • b y)‖ ^ 2 ≤ (1 - 2 * α * h + h ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
  have e : (x + h • b x) - (y + h • b y) = (x - y) + h • (b x - b y) := by
    rw [smul_sub]; abel
  rw [e, norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : inner ℝ (x - y) (b x - b y) ≤ -α * ‖x - y‖ ^ 2 := by
    have := hC y x
    rw [real_inner_comm, norm_sub_rev] at this
    exact this
  have h2 : ‖b x - b y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLip x y) 2
  nlinarith [mul_le_mul_of_nonneg_left h1 hh, mul_le_mul_of_nonneg_left h2 (sq_nonneg h)]

theorem eulerSeq_contract {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 ≤ α) (hαL : α ≤ L) (hh : 0 ≤ h)
    (x y : SDEState d) (z : ℕ → SDEState d) (n : ℕ) :
    ‖eulerSeq b σ h x z n - eulerSeq b σ h y z n‖ ^ 2
      ≤ (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ n * ‖x - y‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerSeq_succ, eulerSeq_succ]
    have e : eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • z n -
        (eulerSeq b σ h y z n + h • b (eulerSeq b σ h y z n) + σ • z n)
        = (eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n)) -
          (eulerSeq b σ h y z n + h • b (eulerSeq b σ h y z n)) := by abel
    rw [e]
    refine (drift_step_contract b h hLip hC hh _ _).trans ?_
    have hq : 0 ≤ 1 - 2 * α * h + h ^ 2 * L ^ 2 := by
      nlinarith [sq_nonneg (1 - α * h), mul_le_mul hαL hαL hα (hα.trans hαL), sq_nonneg h]
    calc (1 - 2 * α * h + h ^ 2 * L ^ 2) * ‖eulerSeq b σ h x z n - eulerSeq b σ h y z n‖ ^ 2
        ≤ (1 - 2 * α * h + h ^ 2 * L ^ 2) * ((1 - 2 * α * h + h ^ 2 * L ^ 2) ^ n * ‖x - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = _ := by ring

end euler

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h0 : (gaussianReal 0 v)[id] = 0 := by simpa using integral_id_gaussianReal (μ := 0) (v := v)
  have := variance_of_integral_eq_zero (μ := gaussianReal 0 v) measurable_id.aemeasurable h0
  rw [variance_id_gaussianReal] at this
  rw [this]; rfl

theorem integrable_sq_gaussianReal (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).integrable_sq

variable {d : ℕ}

theorem measurable_toLp : Measurable (fun x : Fin d → ℝ => (WithLp.toLp 2 x : SDEState d)) := by
  fun_prop

theorem integrable_gaussInc_iff (s : ℝ) {F : SDEState d → ℝ} (hF : AEStronglyMeasurable F (gaussInc d s)) :
    Integrable F (gaussInc d s) ↔
      Integrable (fun x : Fin d → ℝ => F (WithLp.toLp 2 x))
        (Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  unfold gaussInc at hF ⊢
  exact integrable_map_measure hF measurable_toLp.aemeasurable

theorem integral_gaussInc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (s : ℝ)
    (F : SDEState d → G) (hF : AEStronglyMeasurable F (gaussInc d s)) :
    ∫ ξ, F ξ ∂gaussInc d s
      = ∫ x, F (WithLp.toLp 2 x) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  unfold gaussInc at hF ⊢
  rw [integral_map measurable_toLp.aemeasurable hF]

theorem integrable_norm_sq_gaussInc (s : ℝ) : Integrable (fun ξ : SDEState d => ‖ξ‖ ^ 2) (gaussInc d s) := by
  rw [integrable_gaussInc_iff s (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine integrable_finsetSum _ fun i _ => ?_
  exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
    (f := fun x : ℝ => x ^ 2) (integrable_sq_gaussianReal _)

theorem integral_norm_sq_gaussInc (s : ℝ) (hs : 0 ≤ s) :
    ∫ ξ, ‖ξ‖ ^ 2 ∂gaussInc d s = d * s := by
  rw [integral_gaussInc s _ (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval
    (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
    (f := fun x : ℝ => x ^ 2) (integrable_sq_gaussianReal _))]
  have : ∀ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal)
      = s := fun i => by
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x ^ 2) (by fun_prop), integral_sq_gaussianReal, Real.coe_toNNReal _ hs]
  simp [this]

theorem integrable_gaussInc_id (s : ℝ) : Integrable (fun ξ : SDEState d => ξ) (gaussInc d s) := by
  refine Integrable.mono' ((integrable_norm_sq_gaussInc s).add (integrable_const (1:ℝ)))
    (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ]

theorem integral_inner_gaussInc (s : ℝ) (v : SDEState d) :
    ∫ ξ, inner ℝ v ξ ∂gaussInc d s = 0 := by
  rw [integral_gaussInc s _ (by fun_prop)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Real.ringHom_apply]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x * v i) (by fun_prop), integral_mul_const,
      integral_id_gaussianReal, zero_mul]
  · exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x * v i)
      ((memLp_id_gaussianReal 1).integrable le_rfl |>.mul_const _)

theorem integral_id_gaussInc (s : ℝ) : ∫ ξ, ξ ∂gaussInc d s = (0 : SDEState d) := by
  have h : ∀ v : SDEState d, inner ℝ v (∫ ξ, ξ ∂gaussInc d s) = 0 := fun v => by
    rw [← integral_inner (integrable_gaussInc_id s)]; exact integral_inner_gaussInc s v
  simpa using h (∫ ξ, ξ ∂gaussInc d s)

theorem integral_norm_add_sq_gaussInc (s : ℝ) (hs : 0 ≤ s) (y : SDEState d) (c : ℝ) :
    ∫ ξ, ‖y + c • ξ‖ ^ 2 ∂gaussInc d s = ‖y‖ ^ 2 + c ^ 2 * (d * s) := by
  have e : ∀ ξ : SDEState d, ‖y + c • ξ‖ ^ 2 = ‖y‖ ^ 2 + 2 * c * inner ℝ y ξ + c ^ 2 * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [e]
  have i1 : Integrable (fun ξ : SDEState d => inner ℝ y ξ) (gaussInc d s) :=
    (integrable_gaussInc_id s).const_inner y
  rw [integral_add (by fun_prop) ((integrable_norm_sq_gaussInc s).const_mul _),
    integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_gaussInc, integral_norm_sq_gaussInc s hs]
  simp

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

variable {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)

theorem continuous_of_normLip {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (g : E → F) {L : ℝ} (hLip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) : Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := (max L 0).toNNReal) (fun x y => ?_)).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
  exact (hLip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- one-step drift inequality behind (48). -/
theorem drift_step_moment {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (y xs : SDEState d) :
    ‖y + h • b y - xs‖ ^ 2 ≤ (1 - α * h / 2) * ‖y - xs‖ ^ 2 + h * (‖b xs‖ ^ 2 * (1 / α + h)) := by
  have hL : 0 < L ^ 2 := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · rw [hL0] at hhα; simp at hhα; linarith
    · positivity
  have hhL : h * L ^ 2 ≤ α / 2 := by
    rw [le_div_iff₀ (by positivity)] at hhα; nlinarith
  have e : y + h • b y - xs = ((y + h • b y) - (xs + h • b xs)) + h • b xs := by abel
  have hc := drift_step_contract b h hLip hC hh.le y xs
  set A := (y + h • b y) - (xs + h • b xs)
  rw [e, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hh, inner_smul_right]
  have hin : 2 * (h * inner ℝ A (b xs)) ≤ α * h * ‖A‖ ^ 2 + h / α * ‖b xs‖ ^ 2 := by
    have h1 : inner ℝ A (b xs) ≤ ‖A‖ * ‖b xs‖ := real_inner_le_norm _ _
    have h2 : 2 * (‖A‖ * ‖b xs‖) ≤ α * ‖A‖ ^ 2 + ‖b xs‖ ^ 2 / α := by
      rw [← sub_nonneg]
      have : α * ‖A‖ ^ 2 + ‖b xs‖ ^ 2 / α - 2 * (‖A‖ * ‖b xs‖)
          = (α * ‖A‖ - ‖b xs‖) ^ 2 / α := by field_simp; ring
      rw [this]; positivity
    have : 2 * (h * inner ℝ A (b xs)) ≤ h * (α * ‖A‖ ^ 2 + ‖b xs‖ ^ 2 / α) := by nlinarith
    calc _ ≤ _ := this
      _ = _ := by ring
  have hq : (1 + α * h) * (1 - 2 * α * h + h ^ 2 * L ^ 2) ≤ 1 - α * h / 2 := by
    nlinarith [mul_pos hα hh, mul_le_mul_of_nonneg_left hhL hh.le]
  have h1 := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 1 + α * h)
  have h2 := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖y - xs‖)
  have e2 : h / α * ‖b xs‖ ^ 2 + (h * ‖b xs‖) ^ 2 = h * (‖b xs‖ ^ 2 * (1 / α + h)) := by ring
  nlinarith

/-- One Gaussian step: `E|y + h b(y) + σ ξ − x⋆|² = |y + h b(y) − x⋆|² + σ² d h`. -/
theorem lintegral_one_step (hh : 0 ≤ h) (y xs : SDEState d) :
    ∫⁻ ξ, ENNReal.ofReal (‖y + h • b y + σ • ξ - xs‖ ^ 2) ∂gaussInc d h
      = ENNReal.ofReal (‖y + h • b y - xs‖ ^ 2 + σ ^ 2 * (d * h)) := by
  have e : ∀ ξ : SDEState d, y + h • b y + σ • ξ - xs = (y + h • b y - xs) + σ • ξ := fun ξ => by abel
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_norm_add_sq_gaussInc h hh]
  · have hi := (integrable_norm_sq_gaussInc (d := d) h)
    refine Integrable.mono' ((hi.const_mul (2 * σ ^ 2)).add (integrable_const (2 * ‖y + h • b y - xs‖ ^ 2)))
      (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Real.norm_eq_abs, abs_pow, abs_norm, Pi.add_apply]
    have := norm_add_le (y + h • b y - xs) (σ • ξ)
    rw [norm_smul, Real.norm_eq_abs] at this
    have hσ : |σ| ^ 2 = σ ^ 2 := sq_abs σ
    nlinarith [sq_nonneg (‖y + h • b y - xs‖ - |σ| * ‖ξ‖), norm_nonneg (y + h • b y - xs + σ • ξ),
      abs_nonneg σ, norm_nonneg ξ, norm_nonneg (y + h • b y - xs)]
  · exact Filter.Eventually.of_forall fun ξ => sq_nonneg _

theorem lintegral_eulerSeq_succ (hb : Measurable b) (x : SDEState d) (n : ℕ)
    (F : SDEState d → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F (eulerSeq b σ h x z (n + 1)) ∂noiseLaw d h
      = ∫⁻ z, ∫⁻ ξ, F (eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • ξ) ∂gaussInc d h
          ∂noiseLaw d h := by
  unfold noiseLaw
  rw [lintegral_splice (gaussInc d h) n (fun z => F (eulerSeq b σ h x z (n + 1)))
    (hF.comp (measurable_eulerSeq_z b σ h hb x (n + 1)))]
  congr 1; funext z
  simp_rw [eulerSeq_splice_add]
  rw [← lintegral_eval_zero (gaussInc d h)
    (fun ξ => F (eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • ξ)) (by fun_prop)]
  rfl

/-- Lemma 5.1 (i) at the grid times (canonical form). -/
theorem eulerSeq_moment {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (x xs : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2) ∂noiseLaw d h
      ≤ ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ n
          + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by
  have hbc : Continuous b := continuous_of_normLip b hLip
  have hb := hbc.measurable
  have hL : 0 < L := hα.trans_le hαL
  have hq0 : 0 ≤ 1 - α * h / 2 := by
    have : h * L ^ 2 ≤ α / 2 := by
      rw [le_div_iff₀ (by positivity)] at hhα; nlinarith
    nlinarith [mul_le_mul hαL hαL hα.le hL.le, mul_pos hα hh]
  set K : ℝ := ‖b xs‖ ^ 2 * (α / (2 * L ^ 2) + 1 / α) + σ ^ 2 * d with hK
  have hC2 : ‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α = 2 * K / α := by
    rw [hK]; field_simp
  rw [hC2]
  have hK0 : 0 ≤ K := by positivity
  -- stronger induction: u_n ≤ q^n u0 + C(1 - q^n)
  suffices H : ∀ n, ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2) ∂noiseLaw d h
      ≤ ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ n + 2 * K / α * (1 - (1 - α * h / 2) ^ n)) by
    refine (H n).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (1 - α * h / 2) ^ n := pow_nonneg hq0 n
    have : 0 ≤ 2 * K / α := by positivity
    nlinarith
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lintegral_eulerSeq_succ b σ h hb x n (fun y => ENNReal.ofReal (‖y - xs‖ ^ 2)) (by fun_prop)]
    simp_rw [lintegral_one_step b σ h hh.le]
    calc ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) - xs‖ ^ 2
            + σ ^ 2 * (d * h)) ∂noiseLaw d h
        ≤ ∫⁻ z, (ENNReal.ofReal (1 - α * h / 2) * ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2)
            + ENNReal.ofReal (h * K)) ∂noiseLaw d h := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := drift_step_moment b h hLip hC hα hαL hh hhα (eulerSeq b σ h x z n) xs
          have hhb : h * (‖b xs‖ ^ 2 * (1 / α + h)) ≤ h * (‖b xs‖ ^ 2 * (α / (2 * L ^ 2) + 1 / α)) := by
            have : 1 / α + h ≤ α / (2 * L ^ 2) + 1 / α := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (sq_nonneg _)) hh.le
          rw [hK]; nlinarith
      _ = ENNReal.ofReal (1 - α * h / 2) * ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2) ∂noiseLaw d h
            + ENNReal.ofReal (h * K) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by
            exact (ENNReal.measurable_ofReal.comp
              ((((measurable_eulerSeq_z b σ h hb x n).sub_const xs).norm).pow_const 2))),
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 - α * h / 2) * ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ n
            + 2 * K / α * (1 - (1 - α * h / 2) ^ n)) + ENNReal.ofReal (h * K) := by gcongr
      _ = ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ (n + 1)
            + 2 * K / α * (1 - (1 - α * h / 2) ^ (n + 1))) := by
          have hp : 0 ≤ (1 - α * h / 2) ^ n := pow_nonneg hq0 n
          have hp1 : (1 - α * h / 2) ^ n ≤ 1 := pow_le_one₀ hq0 (by nlinarith [mul_pos hα hh])
          rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (by
            apply mul_nonneg hq0; nlinarith [sq_nonneg ‖x - xs‖, div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK0) hα.le])
            (by positivity)]
          congr 1
          rw [pow_succ]; field_simp; ring

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section cs
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_mul_of_sq {a b : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (ha2 : Integrable (fun x => a x ^ 2) μ)
    (hb2 : Integrable (fun x => b x ^ 2) μ) : Integrable (fun x => a x * b x) μ := by
  refine Integrable.mono' ((ha2.add hb2).div_const 2) (ha.mul hb)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|a x| - |b x|), sq_abs (a x), sq_abs (b x)]

theorem abs_integral_mul_le_sqrt {a b : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (ha2 : Integrable (fun x => a x ^ 2) μ)
    (hb2 : Integrable (fun x => b x ^ 2) μ) :
    |∫ x, a x * b x ∂μ| ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have hma : MemLp (fun x => |a x|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq (f := fun x => |a x|) ha.norm).2 (by simpa using ha2)
  have hmb : MemLp (fun x => |b x|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq (f := fun x => |b x|) hb.norm).2 (by simpa using hb2)
  have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg (a x))
    (Filter.Eventually.of_forall fun x => abs_nonneg (b x)) hma hmb
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at this
  refine (abs_integral_le_integral_abs).trans ?_
  simpa [abs_mul] using this

theorem integrable_of_sq [IsFiniteMeasure μ] {a : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (ha2 : Integrable (fun x => a x ^ 2) μ) : Integrable a μ := by
  refine Integrable.mono' ((ha2.add (integrable_const 1)).div_const 2) ha
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|a x| - 1), sq_abs (a x)]

/-- Covariance bound: `|E[ag] − E[a]E[g]| ≤ ‖a‖₂ ‖B‖₂` whenever `|g − c| ≤ B`. -/
theorem abs_cov_le [IsProbabilityMeasure μ] {a g B : Ω → ℝ} (c : ℝ)
    (ha : AEStronglyMeasurable a μ) (hg : AEStronglyMeasurable g μ)
    (ha2 : Integrable (fun x => a x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hB2 : Integrable (fun x => B x ^ 2) μ)
    (hgB : ∀ x, |g x - c| ≤ B x) :
    |∫ x, a x * g x ∂μ - (∫ x, a x ∂μ) * ∫ x, g x ∂μ|
      ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
  have hai := integrable_of_sq ha ha2
  have hgi := integrable_of_sq hg hg2
  set m := ∫ x, a x ∂μ
  have e : ∫ x, a x * g x ∂μ - m * ∫ x, g x ∂μ = ∫ x, (a x - m) * (g x - c) ∂μ := by
    have : ∀ x, (a x - m) * (g x - c) = a x * g x - c * a x - m * g x + m * c := fun x => by ring
    simp_rw [this]
    rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const]
    · simp; ring
    all_goals first
      | exact integrable_mul_of_sq ha hg ha2 hg2
      | exact hai.const_mul _
      | exact hgi.const_mul _
      | exact integrable_const _
      | exact (integrable_mul_of_sq ha hg ha2 hg2).sub (hai.const_mul _)
      | exact ((integrable_mul_of_sq ha hg ha2 hg2).sub (hai.const_mul _)).sub (hgi.const_mul _)
  have ham2 : Integrable (fun x => (a x - m) ^ 2) μ := by
    have : ∀ x, (a x - m) ^ 2 = a x ^ 2 - 2 * m * a x + m ^ 2 := fun x => by ring
    simp_rw [this]
    exact (ha2.sub (hai.const_mul _)).add (integrable_const _)
  have hgc2 : Integrable (fun x => (g x - c) ^ 2) μ := by
    have : ∀ x, (g x - c) ^ 2 = g x ^ 2 - 2 * c * g x + c ^ 2 := fun x => by ring
    simp_rw [this]
    exact (hg2.sub (hgi.const_mul _)).add (integrable_const _)
  rw [e]
  refine (abs_integral_mul_le_sqrt (ha.sub aestronglyMeasurable_const)
    (hg.sub aestronglyMeasurable_const) ham2 hgc2).trans ?_
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  · show ∫ x, (a x - m) ^ 2 ∂μ ≤ ∫ x, a x ^ 2 ∂μ
    have : ∀ x, (a x - m) ^ 2 = a x ^ 2 - 2 * m * a x + m ^ 2 := fun x => by ring
    simp_rw [this]
    rw [integral_add (f := fun x => a x ^ 2 - 2 * m * a x) (g := fun _ => m ^ 2)
      (ha2.sub (hai.const_mul _)) (integrable_const _),
      integral_sub (f := fun x => a x ^ 2) (g := fun x => 2 * m * a x) ha2 (hai.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg m]
  · show ∫ x, (g x - c) ^ 2 ∂μ ≤ ∫ x, B x ^ 2 ∂μ
    refine integral_mono hgc2 hB2 fun x => ?_
    have := hgB x
    have h0 : 0 ≤ B x := (abs_nonneg _).trans this
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2

theorem sum_dist_le (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (N m : ℕ) (hm : m < N) :
    ∑ n ∈ Finset.range N, g (max m n - min m n) ≤ 2 * ∑ k ∈ Finset.range N, g k := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hm.le]
  have h1 : ∑ n ∈ Finset.Ico 0 m, g (max m n - min m n) ≤ ∑ k ∈ Finset.range N, g k := by
    rw [← Finset.range_eq_Ico]
    have : ∀ n ∈ Finset.range m, g (max m n - min m n) = g (m - n) := fun n hn => by
      rw [Finset.mem_range] at hn
      rw [max_eq_left hn.le, min_eq_right hn.le]
    rw [Finset.sum_congr rfl this, ← Finset.sum_range_reflect]
    have e2 : ∀ j ∈ Finset.range m, g (m - (m - 1 - j)) = g (j + 1) := fun j hj => by
      rw [Finset.mem_range] at hj; congr 1; omega
    rw [Finset.sum_congr rfl e2]
    calc ∑ j ∈ Finset.range m, g (j + 1) = ∑ k ∈ Finset.Ico 1 (m + 1), g k := by
          rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
      _ ≤ ∑ k ∈ Finset.range N, g k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
          intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
  have h2 : ∑ n ∈ Finset.Ico m N, g (max m n - min m n) ≤ ∑ k ∈ Finset.range N, g k := by
    have : ∀ n ∈ Finset.Ico m N, g (max m n - min m n) = g (n - m) := fun n hn => by
      rw [Finset.mem_Ico] at hn
      rw [max_eq_right hn.1, min_eq_left hn.1]
    rw [Finset.sum_congr rfl this, Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
    intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  have e : ∑ k ∈ Finset.Ico 0 N, g k = ∑ k ∈ Finset.range N, g k := by rw [Finset.range_eq_Ico]
  linarith

/-- Variance of a weighted sum with covariances controlled by a function of the lag. -/
theorem var_wsum_le [IsProbabilityMeasure μ] (N : ℕ) (D : ℕ → Ω → ℝ)
    (hD : ∀ n, AEStronglyMeasurable (D n) μ) (hD2 : ∀ n, Integrable (fun x => D n x ^ 2) μ)
    (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) (g : ℕ → ℝ)
    (hg0 : ∀ k, 0 ≤ g k)
    (hcov : ∀ m n, m ≤ n → |∫ x, D m x * D n x ∂μ - (∫ x, D m x ∂μ) * ∫ x, D n x ∂μ| ≤ g (n - m)) :
    ∫ x, (∑ n ∈ Finset.range N, w n * D n x
        - ∫ y, ∑ n ∈ Finset.range N, w n * D n y ∂μ) ^ 2 ∂μ
      ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * ∑ k ∈ Finset.range N, g k := by
  have hDi : ∀ n, Integrable (D n) μ := fun n => integrable_of_sq (hD n) (hD2 n)
  set m : ℕ → ℝ := fun n => ∫ x, D n x ∂μ
  set Dc : ℕ → Ω → ℝ := fun n x => D n x - m n
  have hDc : ∀ n, AEStronglyMeasurable (Dc n) μ := fun n => (hD n).sub aestronglyMeasurable_const
  have hDc2 : ∀ n, Integrable (fun x => Dc n x ^ 2) μ := fun n => by
    have : ∀ x, Dc n x ^ 2 = D n x ^ 2 - 2 * m n * D n x + m n ^ 2 := fun x => by
      simp only [Dc]; ring
    simp_rw [this]
    exact ((hD2 n).sub ((hDi n).const_mul _)).add (integrable_const _)
  have e0 : ∫ y, ∑ n ∈ Finset.range N, w n * D n y ∂μ = ∑ n ∈ Finset.range N, w n * m n := by
    rw [integral_finsetSum _ fun n _ => (hDi n).const_mul _]
    exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _
  have e1 : ∀ x, ∑ n ∈ Finset.range N, w n * D n x - ∫ y, ∑ n ∈ Finset.range N, w n * D n y ∂μ
      = ∑ n ∈ Finset.range N, w n * Dc n x := fun x => by
    rw [e0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [Dc]; ring
  simp_rw [e1, sq, Finset.sum_mul_sum]
  have hprod : ∀ i j, Integrable (fun x => Dc i x * Dc j x) μ := fun i j =>
    integrable_mul_of_sq (hDc i) (hDc j) (hDc2 i) (hDc2 j)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hprod i j).const_mul (w i * w j)).congr (Filter.Eventually.of_forall fun x => by ring)]
  have hcv : ∀ i j, ∫ x, Dc i x * Dc j x ∂μ ≤ g (max i j - min i j) := by
    intro i j
    have e : ∫ x, Dc i x * Dc j x ∂μ = ∫ x, D i x * D j x ∂μ - m i * m j := by
      have : ∀ x, Dc i x * Dc j x = D i x * D j x - m j * D i x - m i * D j x + m i * m j :=
        fun x => by simp only [Dc]; ring
      simp_rw [this]
      have hij := integrable_mul_of_sq (hD i) (hD j) (hD2 i) (hD2 j)
      rw [integral_add (f := fun x => D i x * D j x - m j * D i x - m i * D j x)
        (g := fun _ => m i * m j)
        (((hij.sub ((hDi i).const_mul _)).sub ((hDi j).const_mul _))) (integrable_const _),
        integral_sub (f := fun x => D i x * D j x - m j * D i x) (g := fun x => m i * D j x)
        (hij.sub ((hDi i).const_mul _)) ((hDi j).const_mul _),
        integral_sub (f := fun x => D i x * D j x) (g := fun x => m j * D i x)
        hij ((hDi i).const_mul _), integral_const_mul, integral_const_mul,
        integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul, m]; ring
    rw [e]
    rcases le_total i j with hij | hij
    · rw [max_eq_right hij, min_eq_left hij]
      exact (le_abs_self _).trans (hcov i j hij)
    · rw [max_eq_left hij, min_eq_right hij]
      have := hcov j i hij
      rw [mul_comm (m i)]
      have e' : ∫ x, D i x * D j x ∂μ = ∫ x, D j x * D i x ∂μ := by
        congr 1; funext x; ring
      rw [e']
      exact (le_abs_self _).trans this
  calc ∑ i ∈ Finset.range N, ∫ x, ∑ j ∈ Finset.range N, w i * Dc i x * (w j * Dc j x) ∂μ
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i * w j * ∫ x, Dc i x * Dc j x ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ =>
          ((hprod i j).const_mul (w i * w j)).congr (Filter.Eventually.of_forall fun x => by ring)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_const_mul]; congr 1; funext x; ring
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i * η * g (max i j - min i j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hgij : 0 ≤ g (max i j - min i j) := hg0 _
        calc w i * w j * ∫ x, Dc i x * Dc j x ∂μ ≤ w i * w j * g (max i j - min i j) :=
              mul_le_mul_of_nonneg_left (hcv i j) (mul_nonneg (hw0 i) (hw0 j))
          _ ≤ w i * η * g (max i j - min i j) := by
              gcongr
              · exact hw0 i
              · exact hwη j
    _ = ∑ i ∈ Finset.range N, w i * η * ∑ j ∈ Finset.range N, g (max i j - min i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range N, w i * η * (2 * ∑ k ∈ Finset.range N, g k) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hη : 0 ≤ η := (hw0 i).trans (hwη i)
        exact mul_le_mul_of_nonneg_left (sum_dist_le g hg0 N i (Finset.mem_range.1 hi))
          (mul_nonneg (hw0 i) hη)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

end cs

section markov
variable {E S : Type*} [MeasurableSpace E] (μ : Measure E)
  [IsProbabilityMeasure μ]

/-- Markov property in covariance form on the canonical product space. -/
theorem integral_markov (M : ℕ) (Sm Sn : (ℕ → E) → S) (Ψ : S → (ℕ → E) → S)
    (hSm : ∀ z z', Sm (splice M z z') = Sm z) (hSn : ∀ z z', Sn (splice M z z') = Ψ (Sm z) z')
    (F G : S → ℝ) (hFG : Integrable (fun z => F (Sm z) * G (Sn z)) (Measure.infinitePi fun _ => μ))
    (hG : Integrable (fun z => G (Sn z)) (Measure.infinitePi fun _ => μ)) :
    (∫ z, F (Sm z) * G (Sn z) ∂(Measure.infinitePi fun _ => μ)
      = ∫ z, F (Sm z) * ∫ z', G (Ψ (Sm z) z') ∂(Measure.infinitePi fun _ => μ)
          ∂(Measure.infinitePi fun _ => μ)) ∧
    (∫ z, G (Sn z) ∂(Measure.infinitePi fun _ => μ)
      = ∫ z, (∫ z', G (Ψ (Sm z) z') ∂(Measure.infinitePi fun _ => μ))
          ∂(Measure.infinitePi fun _ => μ)) := by
  constructor
  · rw [integral_splice μ M _ hFG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hSm, hSn]
    exact integral_const_mul _ _
  · rw [integral_splice μ M _ hG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hSn]

end markov

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

theorem integrable_and_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) (h0 : ∀ x, 0 ≤ g x) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal M) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ M := by
  refine ⟨⟨hg, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2
    (lt_of_le_of_lt hM ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hg]
  calc (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal ≤ (ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
    _ = M := ENNReal.toReal_ofReal hM0

section ell
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

/-- Second moment of the Euler chain around `x₀`, as an integrable function with explicit bound. -/
theorem eulerSeq_sq_moment (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (x x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h x z n - x₀‖ ^ 2) (noiseLaw d h) ∧
    ∫ z, ‖eulerSeq b σ h x z n - x₀‖ ^ 2 ∂noiseLaw d h
      ≤ ‖x - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have hq0 : 0 ≤ 1 - α * h / 2 := by
    rw [le_div_iff₀ (by positivity)] at hhα; nlinarith
  have hq1 : (1 - α * h / 2) ^ n ≤ 1 := pow_le_one₀ hq0 (by nlinarith)
  have hm := eulerSeq_moment b σ h hLip hC hα hαL hh hhα x x₀ n
  have hM0 : 0 ≤ ‖x - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
    positivity
  refine integrable_and_le_of_lintegral ?_ (fun _ => sq_nonneg _) hM0 (hm.trans
    (ENNReal.ofReal_le_ofReal ?_))
  · exact ((((measurable_eulerSeq_z b σ h hbm x n).sub measurable_const).norm).pow_const 2).aestronglyMeasurable
  · have := mul_le_of_le_one_right (sq_nonneg ‖x - x₀‖) hq1
    linarith

theorem eulerSeq_dist_le (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (x y : SDEState d) (z : ℕ → SDEState d) (k : ℕ) :
    ‖eulerSeq b σ h x z k - eulerSeq b σ h y z k‖
      ≤ Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ := by
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have h2 : 2 * α * h ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hhα
    have : α ^ 2 ≤ L ^ 2 := by nlinarith
    nlinarith
  have hρ : 0 ≤ 1 - 2 * α * h + h ^ 2 * L ^ 2 := by nlinarith [sq_nonneg (h * L)]
  have hpow : Real.sqrt ((1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k)
      = Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) k), ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt hρ]
  have := eulerSeq_contract b σ h hLip hC hα.le hαL hh.le x y z k
  rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (pow_nonneg hρ k), Real.sqrt_sq (norm_nonneg _), hpow] at this
  exact this

/-- Lipschitz test functions of the Euler chain are integrable. -/
theorem integrable_lip_eulerSeq (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : SDEState d) (n : ℕ) :
    Integrable (fun z => f (eulerSeq b σ h x z n)) (noiseLaw d h) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hm := (eulerSeq_sq_moment (σ := σ) hLip hC hα hαL hh hhα x x n).1
  have hn : Integrable (fun z => ‖eulerSeq b σ h x z n - x‖) (noiseLaw d h) :=
    integrable_of_sq (((measurable_eulerSeq_z b σ h hbm x n).sub measurable_const).norm.aestronglyMeasurable)
      (by simpa using hm)
  refine Integrable.mono' ((integrable_const |f x|).add (hn.const_mul K))
    (hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h hbm x n)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have := hf.dist_le_mul (eulerSeq b σ h x z n) x
  rw [Real.dist_eq, dist_eq_norm] at this
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have := abs_sub_abs_le_abs_sub (f (eulerSeq b σ h x z n)) (f x)
  linarith

/-- Weak contraction: `|E f(X^x_k) − E f(X^y_k)| ≤ [f] q^k |x − y|`. -/
theorem abs_integral_lip_eulerSeq_sub_le (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x y : SDEState d) (k : ℕ) :
    |∫ z, f (eulerSeq b σ h x z k) ∂noiseLaw d h - ∫ z, f (eulerSeq b σ h y z k) ∂noiseLaw d h|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ := by
  rw [← integral_sub (integrable_lip_eulerSeq hLip hC hα hαL hh hhα hf x k)
    (integrable_lip_eulerSeq hLip hC hα hαL hh hhα hf y k)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ z, |f (eulerSeq b σ h x z k) - f (eulerSeq b σ h y z k)|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ := fun z => by
    have h1 := hf.dist_le_mul (eulerSeq b σ h x z k) (eulerSeq b σ h y z k)
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h2 := eulerSeq_dist_le (σ := σ) hLip hC hα hαL hh hhα x y z k
    calc _ ≤ K * ‖eulerSeq b σ h x z k - eulerSeq b σ h y z k‖ := h1
      _ ≤ K * (Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left h2 K.2
      _ = _ := by ring
  calc ∫ z, |f (eulerSeq b σ h x z k) - f (eulerSeq b σ h y z k)| ∂noiseLaw d h
      ≤ ∫ z, K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ ∂noiseLaw d h :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hb)
    _ = _ := by simp

theorem integral_norm_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, |g x| ∂μ ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have := abs_integral_mul_le_sqrt (a := fun x => |g x|) (b := fun _ => (1 : ℝ)) hg.norm
    aestronglyMeasurable_const (by simpa using hg2) (by simp)
  simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, smul_eq_mul,
    Real.sqrt_one] at this
  exact (le_abs_self _).trans this

/-- Markov property for the Euler chain, integral form. -/

theorem lip_shift_le (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) (j k : ℕ) :
    |∫ z, f (eulerSeq b σ h x₀ z (j + k)) ∂noiseLaw d h - ∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2)
  set φ : SDEState d → ℝ := fun y => ∫ z', f (eulerSeq b σ h y z' k) ∂noiseLaw d h with hφ
  have hjoint : Measurable (fun p : (ℕ → SDEState d) × (ℕ → SDEState d) =>
      f (eulerSeq b σ h (eulerSeq b σ h x₀ p.1 j) p.2 k)) :=
    hf.continuous.measurable.comp ((measurable_eulerSeq b σ h hbm k).comp
      (((measurable_eulerSeq_z b σ h hbm x₀ j).comp measurable_fst).prodMk measurable_snd))
  have hφm : StronglyMeasurable (fun z => φ (eulerSeq b σ h x₀ z j)) :=
    hjoint.stronglyMeasurable.integral_prod_right'
  have e1 : ∫ z, f (eulerSeq b σ h x₀ z (j + k)) ∂noiseLaw d h
      = ∫ z, φ (eulerSeq b σ h x₀ z j) ∂noiseLaw d h := by
    unfold noiseLaw
    rw [integral_splice _ j _ (integrable_lip_eulerSeq hLip hC hα hαL hh hhα hf x₀ (j + k))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hφ, eulerSeq_splice_add]
    rfl
  have hmom := eulerSeq_sq_moment (σ := σ) hLip hC hα hαL hh hhα x₀ x₀ j
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hmom
  have hnm : AEStronglyMeasurable (fun z => ‖eulerSeq b σ h x₀ z j - x₀‖) (noiseLaw d h) :=
    ((measurable_eulerSeq_z b σ h hbm x₀ j).sub measurable_const).norm.aestronglyMeasurable
  have hn1 : Integrable (fun z => ‖eulerSeq b σ h x₀ z j - x₀‖) (noiseLaw d h) :=
    integrable_of_sq hnm (by simpa using hmom.1)
  have hbd : ∀ z, |φ (eulerSeq b σ h x₀ z j) - φ x₀| ≤ K * q ^ k * ‖eulerSeq b σ h x₀ z j - x₀‖ :=
    fun z => abs_integral_lip_eulerSeq_sub_le hLip hC hα hαL hh hhα hf _ _ k
  have hφi : Integrable (fun z => φ (eulerSeq b σ h x₀ z j)) (noiseLaw d h) := by
    refine Integrable.mono' ((integrable_const |φ x₀|).add (hn1.const_mul (K * q ^ k)))
      hφm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have := abs_sub_abs_le_abs_sub (φ (eulerSeq b σ h x₀ z j)) (φ x₀)
    linarith [hbd z]
  rw [e1, show ∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h = φ x₀ from rfl,
    show φ x₀ = ∫ _z, φ x₀ ∂noiseLaw d h by simp, ← integral_sub hφi (integrable_const _)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ z, |φ (eulerSeq b σ h x₀ z j) - φ x₀| ∂noiseLaw d h
      ≤ ∫ z, K * q ^ k * ‖eulerSeq b σ h x₀ z j - x₀‖ ∂noiseLaw d h :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hn1.const_mul _) (Filter.Eventually.of_forall hbd)
    _ = K * q ^ k * ∫ z, |‖eulerSeq b σ h x₀ z j - x₀‖| ∂noiseLaw d h := by
        rw [integral_const_mul]; simp
    _ ≤ K * q ^ k * Real.sqrt (∫ z, ‖eulerSeq b σ h x₀ z j - x₀‖ ^ 2 ∂noiseLaw d h) := by
        gcongr
        exact integral_norm_le_sqrt hnm hmom.1
    _ ≤ _ := by
        gcongr
        exact hmom.2

/-- Existence of `ℓ_h = lim_n E f(X̄^h_n)` with a geometric rate. -/
theorem ell_exists (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) :
    ∃ ℓ : ℝ, ∀ k : ℕ, |∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h - ℓ|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
  set m : ℕ → ℝ := fun k => ∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h with hm
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) with hq
  set C := (K : ℝ) * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    rw [le_div_iff₀ (by positivity)] at hhα
    nlinarith [mul_pos hα hh]
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hshift : ∀ j k, |m (j + k) - m k| ≤ C * q ^ k := fun j k => by
    have := lip_shift_le (σ := σ) hLip hC hα hαL hh hhα hf x₀ j k
    simp only [hm]
    calc _ ≤ _ := this
      _ = C * q ^ k := by ring
  have hcauchy : CauchySeq m := by
    refine cauchySeq_of_le_geometric q C hq1 fun n => ?_
    rw [Real.dist_eq, abs_sub_comm, add_comm n 1]
    exact hshift 1 n
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨ℓ, fun k => ?_⟩
  have hlim : Filter.Tendsto (fun j => |m (j + k) - m k|) Filter.atTop (nhds |ℓ - m k|) :=
    ((hℓ.comp (Filter.tendsto_add_atTop_nat k)).sub_const _).abs
  have := le_of_tendsto' hlim fun j => hshift j k
  rw [abs_sub_comm] at this
  calc |m k - ℓ| ≤ C * q ^ k := this
    _ = _ := by ring

end ell

theorem euler_weak_limit {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) :
    ∃ ℓ : ℝ, ∀ k : ℕ, |∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h - ℓ|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) :=
  ell_exists hLip hC hα hαL hh hhα hf x₀

end

section


theorem geom_sum_exp_le (x : ℝ) (hx : 0 < x) (N : ℕ) :
    ∑ j ∈ Finset.range N, Real.exp (-x * j) ≤ (1 + x) / x := by
  set q := Real.exp (-x) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have e : ∀ j : ℕ, Real.exp (-x * j) = q ^ j := fun j => by
    rw [hq, ← Real.exp_nat_mul]; ring_nf
  simp_rw [e]
  rw [geom_sum_eq hq1.ne, show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
    rw [← neg_div_neg_eq]; ring_nf]
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : q * Real.exp x = 1 := by rw [hq, ← Real.exp_add]; simp
  have hqN : 0 ≤ q ^ N := pow_nonneg hq0.le N
  rw [div_le_div_iff₀ (by linarith) hx]
  nlinarith

theorem sum_min_exp_le (h a : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 < a) (hah : a * h ≤ 1)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, min h (Real.exp (-(a * h) * k)) ≤ (4 + 2 * Real.log (1 / h)) / a := by
  set K₀ := ⌈Real.log (1 / h) / (a * h)⌉₊ with hK
  have hah0 : 0 < a * h := mul_pos ha hh
  have hlog : Real.log (1 / h) / (a * h) ≤ K₀ := Nat.le_ceil _
  have hl0 : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hK1 : (K₀ : ℝ) < Real.log (1 / h) / (a * h) + 1 := Nat.ceil_lt_add_one (by positivity)
  -- termwise bound
  have hterm : ∀ k : ℕ, min h (Real.exp (-(a * h) * k))
      ≤ (if k < K₀ then h else 0) + h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ)) := by
    intro k
    by_cases hk : k < K₀
    · simp only [hk, if_true]
      have : 0 ≤ h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ)) := by positivity
      linarith [min_le_left h (Real.exp (-(a * h) * k))]
    · simp only [hk, if_false, zero_add]
      push Not at hk
      refine (min_le_right _ _).trans ?_
      have hk' : ((k - K₀ : ℕ) : ℝ) = k - K₀ := by rw [Nat.cast_sub hk]
      rw [hk']
      have hexp : Real.exp (-(a * h) * K₀) ≤ h := by
        have : Real.log (1 / h) ≤ a * h * K₀ := by
          rw [div_le_iff₀ hah0] at hlog; linarith
        calc Real.exp (-(a * h) * K₀) ≤ Real.exp (-Real.log (1 / h)) := by
              apply Real.exp_le_exp.2; linarith
          _ = h := by rw [Real.exp_neg, Real.exp_log (by positivity)]; simp
      calc Real.exp (-(a * h) * k) = Real.exp (-(a * h) * K₀) * Real.exp (-(a * h) * (k - K₀)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ h * Real.exp (-(a * h) * (k - K₀)) := by gcongr
  calc ∑ k ∈ Finset.range N, min h (Real.exp (-(a * h) * k))
      ≤ ∑ k ∈ Finset.range N, ((if k < K₀ then h else 0)
          + h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ))) := Finset.sum_le_sum fun k _ => hterm k
    _ ≤ ∑ k ∈ Finset.range (K₀ + N), (if k < K₀ then h else 0)
          + ∑ k ∈ Finset.range (K₀ + N), h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by positivity
        intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    _ = K₀ * h + h * ∑ j ∈ Finset.range N, Real.exp (-(a * h) * j) + h * K₀ := by
        rw [Finset.sum_range_add, Finset.sum_range_add, Finset.mul_sum]
        have e1 : ∑ k ∈ Finset.range K₀, (if k < K₀ then h else 0) = K₀ * h := by
          rw [Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)]; simp
        have e2 : ∑ k ∈ Finset.range N, (if K₀ + k < K₀ then h else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => if_neg (by omega)
        have e3 : ∑ k ∈ Finset.range K₀, h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ)) = h * K₀ := by
          rw [Finset.sum_congr rfl fun k hk => by
            rw [show k - K₀ = 0 by have := Finset.mem_range.1 hk; omega]]
          simp [mul_comm]
        have e4 : ∑ k ∈ Finset.range N, h * Real.exp (-(a * h) * ((K₀ + k - K₀ : ℕ) : ℝ))
            = ∑ j ∈ Finset.range N, h * Real.exp (-(a * h) * j) := by
          refine Finset.sum_congr rfl fun k _ => by rw [show K₀ + k - K₀ = k by omega]
        rw [e1, e2, e3, e4]; ring
    _ ≤ (4 + 2 * Real.log (1 / h)) / a := by
        have hg := geom_sum_exp_le (a * h) hah0 N
        have h3 : h * ∑ j ∈ Finset.range N, Real.exp (-(a * h) * j) ≤ (1 + a * h) / a := by
          calc h * ∑ j ∈ Finset.range N, Real.exp (-(a * h) * j) ≤ h * ((1 + a * h) / (a * h)) :=
                mul_le_mul_of_nonneg_left hg hh.le
            _ = (1 + a * h) / a := by field_simp
        have h4 : (K₀ : ℝ) * h ≤ Real.log (1 / h) / a + h := by
          have : (K₀ : ℝ) * h < (Real.log (1 / h) / (a * h) + 1) * h :=
            mul_lt_mul_of_pos_right hK1 hh
          have e : (Real.log (1 / h) / (a * h) + 1) * h = Real.log (1 / h) / a + h := by
            field_simp
          linarith
        have h5 : h ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
        have e6 : (4 + 2 * Real.log (1 / h)) / a = 2 * (Real.log (1 / h) / a) + 4 * (1 / a) := by
          field_simp; ring
        have e7 : (1 + a * h) / a = 1 / a + h := by field_simp
        rw [e6]; rw [e7] at h3
        nlinarith

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

theorem lapNormSq_nonneg {d : ℕ} (b : SDEState d → SDEState d) : 0 ≤ lapNormSq b :=
  Real.iSup_nonneg fun _ => sq_nonneg _

/-- Standing hypotheses for a level with coarse step `h`. -/
structure LHyp {d : ℕ} (b : SDEState d → SDEState d) (L α h : ℝ) : Prop where
  lip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖
  conv : MLLangevin.ConvexA1.CondC b α
  hα : 0 < α
  hαL : α ≤ L
  hα1 : α ≤ 1
  c2 : C2Bounded b
  hh : 0 < h
  hhα : h ≤ α / (2 * L ^ 2)
  hh1 : h ≤ 1 / 2

section level
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

theorem LHyp.L2pos (H : LHyp b L α h) : 0 < L ^ 2 := by
  have := lt_of_lt_of_le H.hα H.hαL; positivity

theorem LHyp.hL2 (H : LHyp b L α h) : h * L ^ 2 ≤ α / 2 := by
  have := H.hhα; rw [le_div_iff₀ (by have := H.L2pos; positivity)] at this; linarith

theorem LHyp.half (H : LHyp b L α h) : LHyp b L α (h / 2) where
  lip := H.lip
  conv := H.conv
  hα := H.hα
  hαL := H.hαL
  hα1 := H.hα1
  c2 := H.c2
  hh := by linarith [H.hh]
  hhα := by linarith [H.hhα, H.hh]
  hh1 := by linarith [H.hh1]

theorem LHyp.hbm (H : LHyp b L α h) : Measurable b := (continuous_of_normLip b H.lip).measurable

def pairN {E : Type*} [Add E] (z : ℕ → E) : ℕ → E := fun k => z (2 * k) + z (2 * k + 1)

theorem measurable_pairN : Measurable (pairN : (ℕ → SDEState d) → ℕ → SDEState d) :=
  measurable_pi_lambda _ fun k => (measurable_pi_apply _).add (measurable_pi_apply _)

theorem pairN_splice {E : Type*} [Add E] (m : ℕ) (z z' : ℕ → E) :
    pairN (splice (2 * m) z z') = splice m (pairN z) (pairN z') := by
  funext i
  simp only [pairN, splice]
  by_cases hi : i < m
  · simp [hi, show 2 * i < 2 * m by omega, show 2 * i + 1 < 2 * m by omega]
  · simp only [hi, if_false, show ¬ (2 * i < 2 * m) by omega, show ¬ (2 * i + 1 < 2 * m) by omega]
    congr 2 <;> omega

theorem gradNorm_nonneg' (b : SDEState d → SDEState d) : 0 ≤ gradNorm b :=
  Real.iSup_nonneg fun _ => Real.sqrt_nonneg _

theorem upsilon_ge (b : SDEState d → SDEState d) {σ α L : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hL : 0 < L)
    (x₀ : SDEState d) :
    1 ≤ Upsilon2Sq b σ α L x₀ ∧ ‖b x₀‖ ^ 2 / α ^ 2 + σ ^ 4 * lapNormSq b / L ^ 4 + σ ^ 2 * d / α
      ≤ Upsilon2Sq b σ α L x₀ := by
  unfold Upsilon2Sq
  refine ⟨le_max_left _ _, le_trans ?_ (le_max_right _ _)⟩
  have h1 : 0 ≤ σ * Real.sqrt α / L ^ 3 * gradNorm b * ‖b x₀‖ := by
    have := gradNorm_nonneg' b; positivity
  have h2 : 0 ≤ σ ^ 2 * α * Real.sqrt d / L ^ 3 * gradNorm b := by
    have := gradNorm_nonneg' b; positivity
  have e1 : (α ^ 2)⁻¹ * ‖b x₀‖ ^ 2 = ‖b x₀‖ ^ 2 / α ^ 2 := by ring
  have e2 : σ ^ 4 / L ^ 4 * lapNormSq b = σ ^ 4 * lapNormSq b / L ^ 4 := by ring
  linarith

/-- The Euler moment constant is controlled by `Υ`. -/
theorem M0_le_upsilon (b : SDEState d → SDEState d) {σ α L : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hαL : α ≤ L) (x₀ : SDEState d) :
    ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α ≤ 5 * Upsilon2Sq b σ α L x₀ := by
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  obtain ⟨h1, h2⟩ := upsilon_ge b hσ hα hL x₀
  have hl : 0 ≤ σ ^ 4 * lapNormSq b / L ^ 4 := by
    have := lapNormSq_nonneg b; positivity
  have hLα : 1 / L ^ 2 ≤ 1 / α ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have : ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) ≤ 3 * (‖b x₀‖ ^ 2 / α ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_left hLα (sq_nonneg ‖b x₀‖)
    have e : ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        = ‖b x₀‖ ^ 2 * (1 / L ^ 2) + 2 * (‖b x₀‖ ^ 2 * (1 / α ^ 2)) := by ring
    have e' : ‖b x₀‖ ^ 2 / α ^ 2 = ‖b x₀‖ ^ 2 * (1 / α ^ 2) := by ring
    rw [e, e']; linarith
  have : 0 ≤ σ ^ 2 * d / α := by positivity
  have : 0 ≤ ‖b x₀‖ ^ 2 / α ^ 2 := by positivity
  have e2 : 2 * σ ^ 2 * d / α = 2 * (σ ^ 2 * d / α) := by ring
  rw [e2]; linarith

theorem confl_real (u α h σ B Y Λ D Υ : ℝ) (hα : 0 < α) (hu : 1 ≤ u) (hh : 0 < h)
    (hhL : h * (u * α) ^ 2 ≤ α / 2) (hB : 0 ≤ B) (hY : 0 ≤ Y) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hU : B / α ^ 2 + σ ^ 4 * Λ / (u * α) ^ 4 + σ ^ 2 * D / α ≤ Υ) :
    2 * h ^ 2 / α * (((u * α) ^ 2 / (4 * α) + h * (u * α) ^ 2 / 16) * (2 * B
          + 2 * (u * α) ^ 2 * (Y + (B * (1 / (u * α) ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * D / α)))
          + (σ ^ 4 * Λ / (16 * α) + (u * α) ^ 2 * σ ^ 2 * D / 8))
      ≤ h ^ 2 * (((u * α) ^ 2 / α) ^ 2 * (5 * Υ + 5 / 4 * Y)) := by
  have hu0 : 0 < u := by linarith
  have hc1 : (u * α) ^ 2 / (4 * α) + h * (u * α) ^ 2 / 16 ≤ 5 * (u * α) ^ 2 / (16 * α) := by
    have h1 : h * (u * α) ^ 2 ≤ α := by linarith
    have : α ≤ (u * α) ^ 2 / α := by
      rw [le_div_iff₀ hα]; nlinarith [mul_pos hα hα, mul_le_mul_of_nonneg_right hu (le_of_lt hα)]
    have e : 5 * (u * α) ^ 2 / (16 * α) = (u * α) ^ 2 / (4 * α) + ((u * α) ^ 2 / α) / 16 := by
      field_simp; ring
    rw [e]; linarith
  have hbr : 0 ≤ 2 * B + 2 * (u * α) ^ 2 * (Y + (B * (1 / (u * α) ^ 2 + 2 / α ^ 2)
      + 2 * σ ^ 2 * D / α)) := by positivity
  have step1 := mul_le_mul_of_nonneg_right hc1 hbr
  have hpos : 0 ≤ 2 * h ^ 2 / α := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left step1 _) hpos) ?_
  have eL : 2 * h ^ 2 / α * (5 * (u * α) ^ 2 / (16 * α) * (2 * B + 2 * (u * α) ^ 2 * (Y
      + (B * (1 / (u * α) ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * D / α)))
      + (σ ^ 4 * Λ / (16 * α) + (u * α) ^ 2 * σ ^ 2 * D / 8))
      = h ^ 2 * (5 / 2 * u ^ 2 * B + 5 / 2 * u ^ 4 * B + 5 / 4 * u ^ 4 * α ^ 2 * Y
        + 5 / 2 * u ^ 4 * α * σ ^ 2 * D + σ ^ 4 * Λ / (8 * α ^ 2) + u ^ 2 * α * σ ^ 2 * D / 4) := by
    field_simp; ring
  have eU : 5 * (u ^ 4 * α ^ 2) * (B / α ^ 2 + σ ^ 4 * Λ / (u * α) ^ 4 + σ ^ 2 * D / α)
      = 5 * u ^ 4 * B + 5 * (σ ^ 4 * Λ / α ^ 2) + 5 * u ^ 4 * (α * σ ^ 2 * D) := by
    field_simp; try ring
  have eR : h ^ 2 * (((u * α) ^ 2 / α) ^ 2 * (5 * Υ + 5 / 4 * Y))
      = h ^ 2 * (5 * (u ^ 4 * α ^ 2) * Υ + 5 / 4 * u ^ 4 * α ^ 2 * Y) := by
    field_simp; try ring
  rw [eL, eR]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  have h1 := mul_le_mul_of_nonneg_left hU (by positivity : (0:ℝ) ≤ 5 * (u ^ 4 * α ^ 2))
  rw [eU] at h1
  have hu2 : u ^ 2 ≤ u ^ 4 := by nlinarith [one_le_pow₀ (n := 2) hu]
  have hsd : 0 ≤ α * σ ^ 2 * D := by positivity
  have hl : 0 ≤ σ ^ 4 * Λ / α ^ 2 := by positivity
  have e3 : σ ^ 4 * Λ / (8 * α ^ 2) = (1 / 8) * (σ ^ 4 * Λ / α ^ 2) := by ring
  have e5 : 5 / 2 * u ^ 4 * α * σ ^ 2 * D = 5 / 2 * (u ^ 4 * (α * σ ^ 2 * D)) := by ring
  have e6 : u ^ 2 * α * σ ^ 2 * D / 4 = 1 / 4 * (u ^ 2 * (α * σ ^ 2 * D)) := by ring
  have e7 : 5 / 2 * u ^ 2 * B = 5 / 2 * (u ^ 2 * B) := by ring
  have e8 : 5 / 2 * u ^ 4 * B = 5 / 2 * (u ^ 4 * B) := by ring
  have e9 : 5 * u ^ 4 * B = 5 * (u ^ 4 * B) := by ring
  rw [e3, e5, e6, e7, e8]; rw [e9] at h1
  have p1 := mul_le_mul_of_nonneg_right hu2 hB
  have p2 := mul_le_mul_of_nonneg_right hu2 hsd
  have p3 : 0 ≤ u ^ 4 * (α * σ ^ 2 * D) := by positivity
  have p4 : 0 ≤ u ^ 4 * B := by positivity
  linarith

/-- The confluence constant from a start `y`, relative to `Υ` and `λ = L²/α`. -/
theorem confl_const_le (H : LHyp b L α h) (hσ : 0 < σ) (x₀ y : SDEState d) :
    2 * h ^ 2 / α * ((L ^ 2 / (4 * α) + h * L ^ 2 / 16) * (2 * ‖b x₀‖ ^ 2
          + 2 * L ^ 2 * (‖y - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8))
      ≤ h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀ + 5 / 4 * ‖y - x₀‖ ^ 2)) := by
  have hα := H.hα
  have hL : 0 < L := lt_of_lt_of_le hα H.hαL
  obtain ⟨-, hU⟩ := upsilon_ge b hσ hα hL x₀
  have hu : 1 ≤ L / α := by rw [le_div_iff₀ hα]; linarith [H.hαL]
  have hLu : L / α * α = L := by field_simp
  have := confl_real (L / α) α h σ (‖b x₀‖ ^ 2) (‖y - x₀‖ ^ 2) (lapNormSq b) (d : ℝ)
    (Upsilon2Sq b σ α L x₀) hα hu H.hh (by rw [hLu]; exact H.hL2) (sq_nonneg _) (sq_nonneg _)
    (lapNormSq_nonneg b) (Nat.cast_nonneg d) (by rw [hLu]; exact hU)
  rw [hLu] at this
  exact this

theorem lip_abs_le {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (x y : SDEState d) :
    |f x - f y| ≤ K * ‖x - y‖ := by
  have := hf.dist_le_mul x y; rwa [Real.dist_eq, dist_eq_norm] at this

theorem LHyp.hhα' (H : LHyp b L α h) : h ≤ α / L ^ 2 := by
  have h2 := H.L2pos
  calc h ≤ α / (2 * L ^ 2) := H.hhα
    _ ≤ α / L ^ 2 := div_le_div_of_nonneg_left H.hα.le h2 (by linarith)

theorem LHyp.hlam (H : LHyp b L α h) : h * (L ^ 2 / α) ≤ 1 / 2 := by
  have := H.hL2; rw [mul_div_assoc', div_le_iff₀ H.hα]; linarith

/-- Fine chain (step `h/2`) second moment. -/
theorem fine_moment (H : LHyp b L α h) (x x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ (h / 2) x z n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ (h / 2) x z n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ ‖x - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) :=
  eulerSeq_sq_moment H.lip H.conv H.hα H.hαL H.half.hh H.half.hhα x x₀ n

theorem measurable_coarse (H : LHyp b L α h) (y : SDEState d) (n : ℕ) :
    Measurable (fun z : ℕ → SDEState d => eulerSeq b σ h y (pairN z) n) :=
  (measurable_eulerSeq_z b σ h H.hbm y n).comp measurable_pairN

theorem measurable_fine (H : LHyp b L α h) (y : SDEState d) (n : ℕ) :
    Measurable (fun z : ℕ → SDEState d => eulerSeq b σ (h / 2) y z n) :=
  measurable_eulerSeq_z b σ (h / 2) H.hbm y n

/-- Confluence (coarse vs fine from the same start) in integral form. -/
theorem confl_int (H : LHyp b L α h) (hσ : 0 < σ) (x₀ y : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2)
      (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀ + 5 / 4 * ‖y - x₀‖ ^ 2)) := by
  have hc := confluence_canonical (σ := σ) H.lip H.conv H.hα H.hαL H.c2 H.hh H.hhα' y x₀ n
  have hb := confl_const_le (σ := σ) H hσ x₀ y
  have hU := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  refine integrable_and_le_of_lintegral
    (((measurable_coarse H y n).sub (measurable_fine H y (2 * n))).norm.pow_const 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) (by positivity) (hc.trans (ENNReal.ofReal_le_ofReal hb))

/-- Coarse chain second moment, via the triangle inequality through the fine chain. -/
theorem coarse_moment (H : LHyp b L α h) (hσ : 0 < σ) (x₀ y : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ 2 * (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀ + 5 / 4 * ‖y - x₀‖ ^ 2)))
        + 2 * (‖y - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by
  obtain ⟨i1, b1⟩ := confl_int (σ := σ) H hσ x₀ y n
  obtain ⟨i2, b2⟩ := fine_moment (σ := σ) H y x₀ (2 * n)
  have hle : ∀ z, ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2
      ≤ 2 * ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2
        + 2 * ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖ ^ 2 := fun z => by
    have := norm_add_le (eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n))
      (eulerSeq b σ (h / 2) y z (2 * n) - x₀)
    rw [sub_add_sub_cancel] at this
    nlinarith [norm_nonneg (eulerSeq b σ h y (pairN z) n - x₀),
      sq_nonneg (‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖
        - ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖)]
  have iS : Integrable (fun z => 2 * ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2
        + 2 * ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖ ^ 2) (noiseLaw d (h / 2)) :=
    (i1.const_mul 2).add (i2.const_mul 2)
  have iY : Integrable (fun z => ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2) (noiseLaw d (h / 2)) :=
    iS.mono' (((measurable_coarse H y n).sub_const x₀).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle z)
  refine ⟨iY, ?_⟩
  calc _ ≤ ∫ z, (2 * ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2
        + 2 * ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖ ^ 2) ∂noiseLaw d (h / 2) :=
        integral_mono iY iS hle
    _ = 2 * ∫ z, ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2 ∂noiseLaw d (h / 2)
        + 2 * ∫ z, ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖ ^ 2 ∂noiseLaw d (h / 2) := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

theorem sqrt_le_exp_half (x : ℝ) : Real.sqrt (1 + x) ≤ Real.exp (x / 2) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc Real.sqrt (1 + x) ≤ Real.sqrt (Real.exp x) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (Real.exp (x / 2) ^ 2) := by rw [sq, ← Real.exp_add]; ring_nf
    _ = Real.exp (x / 2) := Real.sqrt_sq (Real.exp_pos _).le

theorem coarse_contract (H : LHyp b L α h) (x y : SDEState d) (z : ℕ → SDEState d) (k : ℕ) :
    ‖eulerSeq b σ h x z k - eulerSeq b σ h y z k‖
      ≤ Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * ‖x - y‖ := by
  refine (eulerSeq_dist_le H.lip H.conv H.hα H.hαL H.hh H.hhα x y z k).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 := sqrt_le_exp_half (-2 * α * h + h ^ 2 * L ^ 2)
  rw [show 1 + (-2 * α * h + h ^ 2 * L ^ 2) = 1 - 2 * α * h + h ^ 2 * L ^ 2 by ring] at h1
  calc Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
      ≤ Real.exp ((-2 * α * h + h ^ 2 * L ^ 2) / 2) ^ k :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 k
    _ = Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

theorem fine_contract (H : LHyp b L α h) (x y : SDEState d) (z : ℕ → SDEState d) (k : ℕ) :
    ‖eulerSeq b σ (h / 2) x z (2 * k) - eulerSeq b σ (h / 2) y z (2 * k)‖
      ≤ Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * ‖x - y‖ := by
  have Hh := H.half
  refine (eulerSeq_dist_le Hh.lip Hh.conv Hh.hα Hh.hαL Hh.hh Hh.hhα x y z (2 * k)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hc0 : 0 ≤ 1 - 2 * α * (h / 2) + (h / 2) ^ 2 * L ^ 2 := by
    have := mul_le_mul H.hα1 H.hh1 H.hh.le zero_le_one
    nlinarith [sq_nonneg (h / 2 * L)]
  rw [pow_mul, Real.sq_sqrt hc0]
  have h1 : 1 - 2 * α * (h / 2) + (h / 2) ^ 2 * L ^ 2 ≤ Real.exp (-((α - h * L ^ 2 / 2) * h)) := by
    have := Real.add_one_le_exp (-((α - h * L ^ 2 / 2) * h))
    have : 0 ≤ h ^ 2 * L ^ 2 := by positivity
    nlinarith
  calc (1 - 2 * α * (h / 2) + (h / 2) ^ 2 * L ^ 2) ^ k
      ≤ Real.exp (-((α - h * L ^ 2 / 2) * h)) ^ k := pow_le_pow_left₀ hc0 h1 k
    _ = Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Square integrability of a Lipschitz functional of a random point with finite second moment. -/
theorem lip_comp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {g : Ω → SDEState d}
    (hg : Measurable g) (x₀ : SDEState d) (hg2 : Integrable (fun ω => ‖g ω - x₀‖ ^ 2) μ) :
    Integrable (fun ω => f (g ω) ^ 2) μ ∧ Integrable (fun ω => f (g ω)) μ := by
  have hm : AEStronglyMeasurable (fun ω => f (g ω)) μ :=
    (hf.continuous.measurable.comp hg).aestronglyMeasurable
  have i2 : Integrable (fun ω => f (g ω) ^ 2) μ := by
    refine ((integrable_const (2 * f x₀ ^ 2)).add (hg2.const_mul (2 * (K : ℝ) ^ 2))).mono'
      (hm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := lip_abs_le hf (g ω) x₀
    have h2 : |f (g ω)| ≤ |f x₀| + K * ‖g ω - x₀‖ := by
      have := abs_sub_abs_le_abs_sub (f (g ω)) (f x₀); linarith
    have h3 : 0 ≤ (K : ℝ) * ‖g ω - x₀‖ := by positivity
    simp only [Pi.add_apply]
    nlinarith [sq_abs (f (g ω)), sq_abs (f x₀), abs_nonneg (f (g ω)), abs_nonneg (f x₀),
      sq_nonneg (|f x₀| - K * ‖g ω - x₀‖)]
  exact ⟨i2, integrable_of_sq hm i2⟩

theorem abs_integral_sub_le_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) {C : ℝ}
    (hC : ∀ ω, |u ω - v ω| ≤ C) : |∫ ω, u ω ∂μ - ∫ ω, v ω ∂μ| ≤ C := by
  rw [← integral_sub hu hv]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => u ω - v ω) (C := C)
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  simpa using this

theorem abs_integral_sub_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    |∫ ω, u ω ∂μ - ∫ ω, v ω ∂μ| ≤ ∫ ω, |u ω - v ω| ∂μ := by
  rw [← integral_sub hu hv]; exact abs_integral_le_integral_abs

/-- The expected difference of fine and coarse `f`-values `k` coarse steps ahead, from `(x, y)`. -/
noncomputable def phiK (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ) (k : ℕ)
    (p : SDEState d × SDEState d) : ℝ :=
  ∫ z, (f (eulerSeq b σ (h / 2) p.1 z (2 * k)) - f (eulerSeq b σ h p.2 (pairN z) k))
    ∂noiseLaw d (h / 2)

section phi
variable {f : SDEState d → ℝ} {K : ℝ≥0}

theorem int_fine (H : LHyp b L α h) (hf : LipschitzWith K f) (x : SDEState d) (n : ℕ) :
    Integrable (fun z => f (eulerSeq b σ (h / 2) x z n)) (noiseLaw d (h / 2)) :=
  (lip_comp_sq hf (measurable_fine H x n) x (fine_moment H x x n).1).2

theorem int_coarse (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (y : SDEState d)
    (n : ℕ) : Integrable (fun z => f (eulerSeq b σ h y (pairN z) n)) (noiseLaw d (h / 2)) :=
  (lip_comp_sq hf (measurable_coarse H y n) y (coarse_moment H hσ y y n).1).2

theorem phiK_eq (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (k : ℕ)
    (p : SDEState d × SDEState d) :
    phiK b σ h f k p = ∫ z, f (eulerSeq b σ (h / 2) p.1 z (2 * k)) ∂noiseLaw d (h / 2)
      - ∫ z, f (eulerSeq b σ h p.2 (pairN z) k) ∂noiseLaw d (h / 2) :=
  integral_sub (int_fine H hf p.1 _) (int_coarse H hσ hf p.2 k)

theorem LHyp.rate_nonneg (H : LHyp b L α h) : 0 ≤ (α - h * L ^ 2 / 2) * h := by
  have := H.hL2; have := H.hh; have := H.hα
  exact mul_nonneg (by linarith) H.hh.le

theorem exp_rate_le_one (H : LHyp b L α h) (k : ℕ) :
    Real.exp (-((α - h * L ^ 2 / 2) * h) * k) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have := H.rate_nonneg
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- Bound A: `|φ_k(x, y)| ≤ K|x − y| + K·√(confluence constant from y)`. -/
theorem phiK_boundA (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (k : ℕ) (x y : SDEState d) :
    |phiK b σ h f k (x, y)| ≤ K * ‖x - y‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀ + 5 / 4 * ‖y - x₀‖ ^ 2))) := by
  rw [phiK_eq H hσ hf]
  simp only
  have e : ∫ z, f (eulerSeq b σ (h / 2) x z (2 * k)) ∂noiseLaw d (h / 2)
      - ∫ z, f (eulerSeq b σ h y (pairN z) k) ∂noiseLaw d (h / 2)
      = (∫ z, f (eulerSeq b σ (h / 2) x z (2 * k)) ∂noiseLaw d (h / 2)
        - ∫ z, f (eulerSeq b σ (h / 2) y z (2 * k)) ∂noiseLaw d (h / 2))
      + (∫ z, f (eulerSeq b σ (h / 2) y z (2 * k)) ∂noiseLaw d (h / 2)
        - ∫ z, f (eulerSeq b σ h y (pairN z) k) ∂noiseLaw d (h / 2)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine abs_integral_sub_le_const (int_fine H hf x _) (int_fine H hf y _) fun z => ?_
    refine (lip_abs_le hf _ _).trans ?_
    have := fine_contract (σ := σ) H x y z k
    have h1 := exp_rate_le_one H k
    have : ‖eulerSeq b σ (h / 2) x z (2 * k) - eulerSeq b σ (h / 2) y z (2 * k)‖ ≤ ‖x - y‖ := by
      nlinarith [norm_nonneg (x - y)]
    exact mul_le_mul_of_nonneg_left this K.2
  · refine (abs_integral_sub_le_integral (int_fine H hf y _) (int_coarse H hσ hf y k)).trans ?_
    obtain ⟨ic, bc⟩ := confl_int (σ := σ) H hσ x₀ y k
    have hmeas : AEStronglyMeasurable (fun z => ‖eulerSeq b σ h y (pairN z) k
        - eulerSeq b σ (h / 2) y z (2 * k)‖) (noiseLaw d (h / 2)) :=
      ((measurable_coarse H y k).sub (measurable_fine H y (2 * k))).norm.aestronglyMeasurable
    have hn := integral_norm_le_sqrt hmeas (by simpa using ic)
    have hpt : ∀ z, |f (eulerSeq b σ (h / 2) y z (2 * k)) - f (eulerSeq b σ h y (pairN z) k)|
        ≤ K * ‖eulerSeq b σ h y (pairN z) k - eulerSeq b σ (h / 2) y z (2 * k)‖ := fun z => by
      rw [norm_sub_rev]; exact lip_abs_le hf _ _
    have iK : Integrable (fun z => (K : ℝ) * ‖eulerSeq b σ h y (pairN z) k
        - eulerSeq b σ (h / 2) y z (2 * k)‖) (noiseLaw d (h / 2)) := by
      refine Integrable.const_mul ?_ _
      exact integrable_of_sq hmeas (by simpa using ic)
    calc _ ≤ ∫ z, (K : ℝ) * ‖eulerSeq b σ h y (pairN z) k - eulerSeq b σ (h / 2) y z (2 * k)‖
          ∂noiseLaw d (h / 2) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) iK
            (Filter.Eventually.of_forall hpt)
      _ = K * ∫ z, |‖eulerSeq b σ h y (pairN z) k - eulerSeq b σ (h / 2) y z (2 * k)‖|
          ∂noiseLaw d (h / 2) := by rw [integral_const_mul]; simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (hn.trans (Real.sqrt_le_sqrt ?_)) K.2
          simpa using bc

/-- Bound B: `|φ_k(x, y) − φ_k(x₀, x₀)| ≤ K e^{−a h k}(|x − x₀| + |y − x₀|)`. -/
theorem phiK_boundB (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (k : ℕ) (x y : SDEState d) :
    |phiK b σ h f k (x, y) - phiK b σ h f k (x₀, x₀)|
      ≤ K * Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * (‖x - x₀‖ + ‖y - x₀‖) := by
  rw [phiK_eq H hσ hf, phiK_eq H hσ hf]
  simp only
  have e : (∫ z, f (eulerSeq b σ (h / 2) x z (2 * k)) ∂noiseLaw d (h / 2)
      - ∫ z, f (eulerSeq b σ h y (pairN z) k) ∂noiseLaw d (h / 2))
      - (∫ z, f (eulerSeq b σ (h / 2) x₀ z (2 * k)) ∂noiseLaw d (h / 2)
      - ∫ z, f (eulerSeq b σ h x₀ (pairN z) k) ∂noiseLaw d (h / 2))
      = (∫ z, f (eulerSeq b σ (h / 2) x z (2 * k)) ∂noiseLaw d (h / 2)
        - ∫ z, f (eulerSeq b σ (h / 2) x₀ z (2 * k)) ∂noiseLaw d (h / 2))
      - (∫ z, f (eulerSeq b σ h y (pairN z) k) ∂noiseLaw d (h / 2)
        - ∫ z, f (eulerSeq b σ h x₀ (pairN z) k) ∂noiseLaw d (h / 2)) := by ring
  rw [e, mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine abs_integral_sub_le_const (int_fine H hf x _) (int_fine H hf x₀ _) fun z => ?_
    refine (lip_abs_le hf _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (fine_contract (σ := σ) H x x₀ z k) K.2
  · refine abs_integral_sub_le_const (int_coarse H hσ hf y _) (int_coarse H hσ hf x₀ _) fun z => ?_
    refine (lip_abs_le hf _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (coarse_contract (σ := σ) H y x₀ (pairN z) k) K.2

end phi

theorem add_sq_le_two (a c : ℝ) : (a + c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := by
  nlinarith [sq_nonneg (a - c)]

theorem integral_lin3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) (c1 c2 c3 : ℝ) :
    ∫ ω, (c1 * A ω + c2 + c3 * B ω) ∂μ = c1 * ∫ ω, A ω ∂μ + c2 + c3 * ∫ ω, B ω ∂μ := by
  rw [integral_add (f := fun ω => c1 * A ω + c2) (g := fun ω => c3 * B ω)
    ((hA.const_mul c1).add (integrable_const c2)) (hB.const_mul c3),
    integral_add (f := fun ω => c1 * A ω) (g := fun _ => c2) (hA.const_mul c1) (integrable_const c2),
    integral_const_mul, integral_const_mul, integral_const]
  simp

theorem sqrt_mul_sqrt_le {A B A0 B0 C : ℝ} (hA : A ≤ A0) (hB : B ≤ B0) (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0)
    (hC : 0 ≤ C) (h : A0 * B0 ≤ C ^ 2) : Real.sqrt A * Real.sqrt B ≤ C := by
  calc Real.sqrt A * Real.sqrt B ≤ Real.sqrt A0 * Real.sqrt B0 :=
        mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (A0 * B0) := (Real.sqrt_mul hA0 _).symm
    _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt h
    _ = C := Real.sqrt_sq hC

/-- The level difference `D_m = f(X^{h/2}_{2m}) − f(X^h_m)` on the canonical space. -/
noncomputable def levD (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (m : ℕ) (z : ℕ → SDEState d) : ℝ :=
  f (eulerSeq b σ (h / 2) x₀ z (2 * m)) - f (eulerSeq b σ h x₀ (pairN z) m)

section cov
variable {f : SDEState d → ℝ} {K : ℝ≥0}

theorem LHyp.hlam_sq (H : LHyp b L α h) : h ^ 2 * (L ^ 2 / α) ^ 2 ≤ 1 / 4 := by
  have h1 := H.hlam
  have h0 : 0 ≤ h * (L ^ 2 / α) := by have := H.hh; have := H.hα; positivity
  have : h ^ 2 * (L ^ 2 / α) ^ 2 = (h * (L ^ 2 / α)) ^ 2 := by ring
  rw [this]; nlinarith

/-- Coarse moment from `x₀`: `E|X^h_n − x₀|² ≤ 12.5 Υ`. -/
theorem coarse_moment0 (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h x₀ (pairN z) n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ h x₀ (pairN z) n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ 25 / 2 * Upsilon2Sq b σ α L x₀ := by
  obtain ⟨i, hb⟩ := coarse_moment (σ := σ) H hσ x₀ x₀ n
  refine ⟨i, hb.trans ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add]
  have hM := M0_le_upsilon b hσ H.hα H.hαL x₀
  have hU := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  have hl := H.hlam_sq
  have e : h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀))
      = (h ^ 2 * (L ^ 2 / α) ^ 2) * (5 * Upsilon2Sq b σ α L x₀) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_right hl (by linarith : (0:ℝ) ≤ 5 * Upsilon2Sq b σ α L x₀)
  linarith

theorem fine_moment0 (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ (h / 2) x₀ z n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ (h / 2) x₀ z n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ 5 * Upsilon2Sq b σ α L x₀ := by
  obtain ⟨i, hb⟩ := fine_moment (σ := σ) H x₀ x₀ n
  refine ⟨i, hb.trans ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  exact M0_le_upsilon b hσ H.hα H.hαL x₀

theorem levD_props (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (m : ℕ) :
    Measurable (levD b σ h f x₀ m) ∧
    Integrable (fun z => levD b σ h f x₀ m z ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, levD b σ h f x₀ m z ^ 2 ∂noiseLaw d (h / 2)
      ≤ (K : ℝ) ^ 2 * (h ^ 2 * (L ^ 2 / α) ^ 2) * (5 * Upsilon2Sq b σ α L x₀) := by
  obtain ⟨ic, bc⟩ := confl_int (σ := σ) H hσ x₀ x₀ m
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at bc
  have hm : Measurable (levD b σ h f x₀ m) :=
    (hf.continuous.measurable.comp (measurable_fine H x₀ (2 * m))).sub
      (hf.continuous.measurable.comp (measurable_coarse H x₀ m))
  have hpt : ∀ z, levD b σ h f x₀ m z ^ 2
      ≤ (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2 :=
    fun z => by
      have := lip_abs_le hf (eulerSeq b σ (h / 2) x₀ z (2 * m)) (eulerSeq b σ h x₀ (pairN z) m)
      rw [norm_sub_rev] at this
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have i2 : Integrable (fun z => levD b σ h f x₀ m z ^ 2) (noiseLaw d (h / 2)) :=
    (ic.const_mul ((K : ℝ) ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨hm, i2, ?_⟩
  calc _ ≤ ∫ z, (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2
        ∂noiseLaw d (h / 2) := integral_mono i2 (ic.const_mul _) hpt
    _ = (K : ℝ) ^ 2 * ∫ z, ‖eulerSeq b σ h x₀ (pairN z) m - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2
        ∂noiseLaw d (h / 2) := integral_const_mul _ _
    _ ≤ (K : ℝ) ^ 2 * (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀))) :=
        mul_le_mul_of_nonneg_left bc (by positivity)
    _ = _ := by ring

theorem boundA_sq (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (m : ℕ) :
    Integrable (fun z => ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)))) ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)))) ^ 2 ∂noiseLaw d (h / 2)
      ≤ 53 * ((K : ℝ) ^ 2 * (h ^ 2 * (L ^ 2 / α) ^ 2) * Upsilon2Sq b σ α L x₀) := by
  obtain ⟨ic, bc⟩ := confl_int (σ := σ) H hσ x₀ x₀ m
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at bc
  obtain ⟨iW, bW⟩ := coarse_moment0 (σ := σ) H hσ x₀ m
  set Υ := Upsilon2Sq b σ α L x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  set Q := (K : ℝ) ^ 2 * (h ^ 2 * (L ^ 2 / α) ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpt : ∀ z, ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)))) ^ 2
      ≤ 2 * (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2
        + 10 * Q * Υ + 5 / 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2 := fun z => by
    refine (add_sq_le_two _ _).trans (le_of_eq ?_)
    have hq : 0 ≤ h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)) := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt hq, norm_sub_rev (eulerSeq b σ (h / 2) x₀ z (2 * m))]
    rw [hQ]; ring
  have hmA : Measurable (fun z => ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)))) ^ 2) := by
    have m1 := measurable_fine (σ := σ) H x₀ (2 * m)
    have m2 := measurable_coarse (σ := σ) H x₀ m
    fun_prop
  have iU : Integrable (fun z => 2 * (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m
      - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2 + 10 * Q * Υ
        + 5 / 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2) (noiseLaw d (h / 2)) :=
    ((ic.const_mul _).add (integrable_const _)).add (iW.const_mul _)
  have iA := iU.mono' hmA.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨iA, (integral_mono iA iU hpt).trans ?_⟩
  rw [integral_lin3 ic iW]
  have h1 := mul_le_mul_of_nonneg_left bc (by positivity : (0:ℝ) ≤ 2 * (K : ℝ) ^ 2)
  have h2 := mul_le_mul_of_nonneg_left bW (by positivity : (0:ℝ) ≤ 5 / 2 * Q)
  have e1 : 2 * (K : ℝ) ^ 2 * (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ))) = 10 * (Q * Υ) := by
    rw [hQ]; ring
  have e2 : 5 / 2 * Q * (25 / 2 * Υ) = 125 / 4 * (Q * Υ) := by ring
  have e3 : 10 * Q * Υ = 10 * (Q * Υ) := by ring
  have e4 : 53 * (Q * Υ) = 53 * (Q * Υ) := rfl
  have hQU : 0 ≤ Q * Υ := by positivity
  rw [e1] at h1; rw [e2] at h2; rw [e3]
  linarith

theorem boundB_sq (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (m : ℕ) (e : ℝ) :
    Integrable (fun z => ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2 ∂noiseLaw d (h / 2)
      ≤ 36 * ((K : ℝ) ^ 2 * e ^ 2 * Upsilon2Sq b σ α L x₀) := by
  obtain ⟨iX, bX⟩ := fine_moment0 (σ := σ) H hσ x₀ (2 * m)
  obtain ⟨iW, bW⟩ := coarse_moment0 (σ := σ) H hσ x₀ m
  set Υ := Upsilon2Sq b σ α L x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  set Q := (K : ℝ) ^ 2 * e ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpt : ∀ z, ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2
      ≤ 2 * Q * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖ ^ 2 + 0
        + 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2 := fun z => by
    rw [mul_add]
    refine (add_sq_le_two _ _).trans (le_of_eq ?_)
    rw [hQ]; ring
  have hmA : Measurable (fun z => ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2) := by
    have m1 := measurable_fine (σ := σ) H x₀ (2 * m)
    have m2 := measurable_coarse (σ := σ) H x₀ m
    fun_prop
  have iU : Integrable (fun z => 2 * Q * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖ ^ 2 + 0
        + 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2) (noiseLaw d (h / 2)) :=
    ((iX.const_mul _).add (integrable_const _)).add (iW.const_mul _)
  have iA := iU.mono' hmA.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨iA, (integral_mono iA iU hpt).trans ?_⟩
  rw [integral_lin3 iX iW]
  have h1 := mul_le_mul_of_nonneg_left bX (by positivity : (0:ℝ) ≤ 2 * Q)
  have h2 := mul_le_mul_of_nonneg_left bW (by positivity : (0:ℝ) ≤ 2 * Q)
  have e1 : 2 * Q * (5 * Υ) = 10 * (Q * Υ) := by ring
  have e2 : 2 * Q * (25 / 2 * Υ) = 25 * (Q * Υ) := by ring
  have hQU : 0 ≤ Q * Υ := by positivity
  rw [e1] at h1; rw [e2] at h2
  have : 36 * ((K : ℝ) ^ 2 * e ^ 2 * Υ) = 36 * (Q * Υ) := by rw [hQ]
  rw [this]
  linarith

theorem measurable_phiK (H : LHyp b L α h) (hf : LipschitzWith K f) (k : ℕ) :
    Measurable (phiK b σ h f k) := by
  have hs : StronglyMeasurable (fun q : (SDEState d × SDEState d) × (ℕ → SDEState d) =>
      f (eulerSeq b σ (h / 2) q.1.1 q.2 (2 * k)) - f (eulerSeq b σ h q.1.2 (pairN q.2) k)) := by
    apply Measurable.stronglyMeasurable
    have m1 : Measurable (fun q : (SDEState d × SDEState d) × (ℕ → SDEState d) =>
        eulerSeq b σ (h / 2) q.1.1 q.2 (2 * k)) :=
      (measurable_eulerSeq b σ (h / 2) H.hbm (2 * k)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have m2 : Measurable (fun q : (SDEState d × SDEState d) × (ℕ → SDEState d) =>
        eulerSeq b σ h q.1.2 (pairN q.2) k) :=
      (measurable_eulerSeq b σ h H.hbm k).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_pairN.comp measurable_snd))
    exact (hf.continuous.measurable.comp m1).sub (hf.continuous.measurable.comp m2)
  exact (hs.integral_prod_right' (ν := noiseLaw d (h / 2))).measurable

/-- Covariance decay of the level differences (analogue of Lemma 3.2 of the source):
`|Cov(D_m, D_{m+k})| ≤ 17 K² (hλ) Υ max(λ, 1) min(h, e^{−a h k})`, `λ = L²/α`, `a = α − hL²/2`. -/
theorem cov_levD (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (m k : ℕ) :
    |∫ z, levD b σ h f x₀ m z * levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)
        - (∫ z, levD b σ h f x₀ m z ∂noiseLaw d (h / 2))
          * ∫ z, levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)|
      ≤ 17 * (K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1
        * min h (Real.exp (-((α - h * L ^ 2 / 2) * h) * k)) := by
  let Sm : (ℕ → SDEState d) → SDEState d × SDEState d := fun z =>
    (eulerSeq b σ (h / 2) x₀ z (2 * m), eulerSeq b σ h x₀ (pairN z) m)
  let Sn : (ℕ → SDEState d) → SDEState d × SDEState d := fun z =>
    (eulerSeq b σ (h / 2) x₀ z (2 * (m + k)), eulerSeq b σ h x₀ (pairN z) (m + k))
  let Ψ : SDEState d × SDEState d → (ℕ → SDEState d) → SDEState d × SDEState d := fun p z' =>
    (eulerSeq b σ (h / 2) p.1 z' (2 * k), eulerSeq b σ h p.2 (pairN z') k)
  let F : SDEState d × SDEState d → ℝ := fun p => f p.1 - f p.2
  have hSm : ∀ z z', Sm (splice (2 * m) z z') = Sm z := fun z z' => by
    simp only [Sm, pairN_splice]
    rw [eulerSeq_splice_le b σ (h / 2) x₀ (2 * m) z z' (2 * m) le_rfl,
      eulerSeq_splice_le b σ h x₀ m (pairN z) (pairN z') m le_rfl]
  have hSn : ∀ z z', Sn (splice (2 * m) z z') = Ψ (Sm z) z' := fun z z' => by
    simp only [Sn, Ψ, Sm, pairN_splice]
    rw [show 2 * (m + k) = 2 * m + 2 * k by ring, eulerSeq_splice_add, eulerSeq_splice_add]
  obtain ⟨hDm, iDm2, bDm⟩ := levD_props (σ := σ) H hσ hf x₀ m
  obtain ⟨hDn, iDn2, -⟩ := levD_props (σ := σ) H hσ hf x₀ (m + k)
  have hFG : Integrable (fun z => F (Sm z) * F (Sn z)) (noiseLaw d (h / 2)) :=
    integrable_mul_of_sq hDm.aestronglyMeasurable hDn.aestronglyMeasurable iDm2 iDn2
  have hG : Integrable (fun z => F (Sn z)) (noiseLaw d (h / 2)) :=
    integrable_of_sq hDn.aestronglyMeasurable iDn2
  obtain ⟨e1, e2⟩ := integral_markov (gaussInc d (h / 2)) (2 * m) Sm Sn Ψ hSm hSn F F hFG hG
  have e1' : ∫ z, levD b σ h f x₀ m z * levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)
      = ∫ z, levD b σ h f x₀ m z * phiK b σ h f k (Sm z) ∂noiseLaw d (h / 2) := e1
  have e2' : ∫ z, levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)
      = ∫ z, phiK b σ h f k (Sm z) ∂noiseLaw d (h / 2) := e2
  rw [e1', e2']
  -- common facts
  set Υ := Upsilon2Sq b σ α L x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  set ek := Real.exp (-((α - h * L ^ 2 / 2) * h) * k) with hek
  have hek0 : 0 ≤ ek := (Real.exp_pos _).le
  have hφm : Measurable (fun z => phiK b σ h f k (Sm z)) :=
    (measurable_phiK (σ := σ) H hf k).comp
      ((measurable_fine H x₀ (2 * m)).prodMk (measurable_coarse H x₀ m))
  obtain ⟨iA, bA⟩ := boundA_sq (K := K) (σ := σ) H hσ x₀ m
  obtain ⟨iB, bB⟩ := boundB_sq (K := K) (σ := σ) H hσ x₀ m ek
  have hgA : ∀ z, |phiK b σ h f k (Sm z) - 0| ≤ (K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m)
      - eulerSeq b σ h x₀ (pairN z) m‖ + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2))) := fun z => by
    rw [sub_zero]; exact phiK_boundA (σ := σ) H hσ hf x₀ k _ _
  have hgB : ∀ z, |phiK b σ h f k (Sm z) - phiK b σ h f k (x₀, x₀)|
      ≤ (K : ℝ) * ek * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
        + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖) := fun z =>
    phiK_boundB (σ := σ) H hσ hf x₀ k _ _
  have hφ2 : Integrable (fun z => phiK b σ h f k (Sm z) ^ 2) (noiseLaw d (h / 2)) := by
    refine iA.mono' (hφm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hgA z; rw [sub_zero] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have cA := abs_cov_le 0 hDm.aestronglyMeasurable hφm.aestronglyMeasurable iDm2 hφ2 iA hgA
  have cB := abs_cov_le _ hDm.aestronglyMeasurable hφm.aestronglyMeasurable iDm2 hφ2 iB hgB
  set lam := L ^ 2 / α with hlam
  have hlam0 : 0 ≤ lam := by have := H.hα; positivity
  have hh0 : 0 ≤ h := H.hh.le
  set Q := (K : ℝ) ^ 2 * (h ^ 2 * lam ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hKU : 0 ≤ (K : ℝ) ^ 2 * Υ := by positivity
  -- bound A in closed form
  have cA' := cA.trans (sqrt_mul_sqrt_le bDm bA (by positivity) (by positivity)
    (by positivity : (0:ℝ) ≤ 17 * ((K : ℝ) ^ 2 * (h * lam) * Υ * lam * h)) (by
      have e : (K : ℝ) ^ 2 * (h ^ 2 * lam ^ 2) * (5 * Υ) * (53 * ((K : ℝ) ^ 2 * (h ^ 2 * lam ^ 2) * Υ))
          = 265 * ((K : ℝ) ^ 2 * (h * lam) * Υ * lam * h) ^ 2 := by ring
      rw [e]; nlinarith [sq_nonneg ((K : ℝ) ^ 2 * (h * lam) * Υ * lam * h)]))
  have cB' := cB.trans (sqrt_mul_sqrt_le bDm bB (by positivity) (by positivity)
    (by positivity : (0:ℝ) ≤ 14 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek)) (by
      have e : (K : ℝ) ^ 2 * (h ^ 2 * lam ^ 2) * (5 * Υ) * (36 * ((K : ℝ) ^ 2 * ek ^ 2 * Υ))
          = 180 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek) ^ 2 := by ring
      rw [e]; nlinarith [sq_nonneg ((K : ℝ) ^ 2 * (h * lam) * Υ * ek)]))
  have hP : 0 ≤ (K : ℝ) ^ 2 * (h * lam) * Υ := by positivity
  have hmx1 : 1 ≤ max lam 1 := le_max_right _ _
  have hmxl : lam ≤ max lam 1 := le_max_left _ _
  rcases le_total h ek with hle | hle
  · rw [min_eq_left hle]
    refine cA'.trans (le_of_le_of_eq ?_ (by ring : 17 * ((K : ℝ) ^ 2 * (h * lam) * Υ * max lam 1 * h)
      = 17 * (K : ℝ) ^ 2 * (h * lam) * Υ * max lam 1 * h))
    have := mul_le_mul_of_nonneg_left hmxl (mul_nonneg hP hh0)
    nlinarith
  · rw [min_eq_right hle]
    refine cB'.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hmx1 (mul_nonneg hP hek0)
    have h2 : 0 ≤ (K : ℝ) ^ 2 * (h * lam) * Υ * ek := mul_nonneg hP hek0
    have e1 : 14 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek) = 14 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek * 1) := by
      ring
    have e2 : 17 * (K : ℝ) ^ 2 * (h * lam) * Υ * max lam 1 * ek
        = 17 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek * max lam 1) := by ring
    rw [e1, e2]
    linarith

/-- Variance of a weighted pathwise sum of level differences (analogue of Lemma 3.2 / Prop. 3.1
of the source with `𝔞 = 2`): for weights `0 ≤ w_n ≤ η`,
`Var(Σ_{n<N} w_n D_n) ≤ 46 η (Σ w) K² (hλ) Υ max(λ,1) (4 + 2 log(1/h)) / α`. -/
theorem var_level (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (N : ℕ) (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) :
    ∫ z, (∑ n ∈ Finset.range N, w n * levD b σ h f x₀ n z
        - ∫ y, ∑ n ∈ Finset.range N, w n * levD b σ h f x₀ n y ∂noiseLaw d (h / 2)) ^ 2
        ∂noiseLaw d (h / 2)
      ≤ 46 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
        * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α := by
  set C := 17 * (K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1
    with hC
  set a := α - h * L ^ 2 / 2 with ha
  have hU : 1 ≤ Upsilon2Sq b σ α L x₀ :=
    (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  have hC0 : 0 ≤ C := by
    have := H.hα; have := H.hh
    have : 0 ≤ max (L ^ 2 / α) 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  have hcov : ∀ m n, m ≤ n → |∫ z, levD b σ h f x₀ m z * levD b σ h f x₀ n z ∂noiseLaw d (h / 2)
      - (∫ z, levD b σ h f x₀ m z ∂noiseLaw d (h / 2)) * ∫ z, levD b σ h f x₀ n z ∂noiseLaw d (h / 2)|
      ≤ C * min h (Real.exp (-(a * h) * ((n - m : ℕ) : ℝ))) := fun m n hmn => by
    have := cov_levD (σ := σ) H hσ hf x₀ m (n - m)
    rw [Nat.add_sub_cancel' hmn] at this
    exact this
  have hv := var_wsum_le N (levD b σ h f x₀) (fun n => (levD_props (σ := σ) H hσ hf x₀ n).1.aestronglyMeasurable)
    (fun n => (levD_props (σ := σ) H hσ hf x₀ n).2.1) w η hw0 hwη
    (fun k => C * min h (Real.exp (-(a * h) * (k : ℝ))))
    (fun k => mul_nonneg hC0 (le_min H.hh.le (Real.exp_pos _).le)) hcov
  refine hv.trans ?_
  have ha0 : 3 * α / 4 ≤ a := by have := H.hL2; rw [ha]; linarith
  have hapos : 0 < a := by have := H.hα; linarith
  have hah : a * h ≤ 1 := by
    have := mul_le_mul H.hα1 H.hh1 H.hh.le zero_le_one
    have : a * h ≤ α * h := mul_le_mul_of_nonneg_right (by rw [ha]; have := H.hL2; nlinarith [H.L2pos, H.hh]) H.hh.le
    linarith
  have hs := sum_min_exp_le h a H.hh (by linarith [H.hh1]) hapos hah N
  rw [← Finset.mul_sum]
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ H.hh]; linarith [H.hh1])
  have hη : 0 ≤ η := (hw0 0).trans (hwη 0)
  have hW : 0 ≤ ∑ n ∈ Finset.range N, w n := Finset.sum_nonneg fun n _ => hw0 n
  have h1 : (4 + 2 * Real.log (1 / h)) / a ≤ (4 + 2 * Real.log (1 / h)) * (4 / (3 * α)) := by
    rw [div_le_iff₀ hapos]
    have : 0 ≤ 4 + 2 * Real.log (1 / h) := by linarith
    have e : (4 + 2 * Real.log (1 / h)) * (4 / (3 * α)) * a
        = (4 + 2 * Real.log (1 / h)) * (4 * a / (3 * α)) := by ring
    rw [e]
    have : 1 ≤ 4 * a / (3 * α) := by rw [le_div_iff₀ (by linarith [H.hα])]; linarith
    nlinarith
  have hP : 0 ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * C := by positivity
  calc 2 * η * (∑ n ∈ Finset.range N, w n) * (C * ∑ i ∈ Finset.range N, min h (Real.exp (-(a * h) * (i : ℝ))))
      = 2 * η * (∑ n ∈ Finset.range N, w n) * C * ∑ i ∈ Finset.range N, min h (Real.exp (-(a * h) * (i : ℝ))) := by ring
    _ ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * C * ((4 + 2 * Real.log (1 / h)) * (4 / (3 * α))) :=
        mul_le_mul_of_nonneg_left (hs.trans h1) hP
    _ = 136 / 3 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
        * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α := by
        rw [hC]; field_simp; ring
    _ ≤ _ := by
        have : 0 ≤ η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α := by
          have := H.hα; have := H.hh
          have : 0 ≤ max (L ^ 2 / α) 1 := le_trans zero_le_one (le_max_right _ _)
          have : 0 ≤ 4 + 2 * Real.log (1 / h) := by linarith
          positivity
        have e1 : 136 / 3 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α
            = 136 / 3 * (η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α) := by ring
        have e2 : 46 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α
            = 46 * (η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α) := by ring
        rw [e1, e2]; linarith

end cov

end level

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

section level0
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ} {f : SDEState d → ℝ} {K : ℝ≥0}

/-- Expected centred `f`-value `k` steps ahead of the single chain started at `x`. -/
noncomputable def phi0 (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (k : ℕ) (x : SDEState d) : ℝ :=
  ∫ z, (f (eulerSeq b σ h x z k) - f x₀) ∂noiseLaw d h

theorem chain_moment0 (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h x₀ z n - x₀‖ ^ 2) (noiseLaw d h) ∧
    ∫ z, ‖eulerSeq b σ h x₀ z n - x₀‖ ^ 2 ∂noiseLaw d h ≤ 5 * Upsilon2Sq b σ α L x₀ := by
  obtain ⟨i, hb⟩ := eulerSeq_sq_moment (σ := σ) H.lip H.conv H.hα H.hαL H.hh H.hhα x₀ x₀ n
  refine ⟨i, hb.trans ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  exact M0_le_upsilon b hσ H.hα H.hαL x₀

theorem int_chain (H : LHyp b L α h) (hf : LipschitzWith K f) (x : SDEState d) (n : ℕ) :
    Integrable (fun z => f (eulerSeq b σ h x z n)) (noiseLaw d h) :=
  integrable_lip_eulerSeq H.lip H.conv H.hα H.hαL H.hh H.hhα hf x n

theorem measurable_phi0 (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d) (k : ℕ) :
    Measurable (phi0 b σ h f x₀ k) := by
  have hs : StronglyMeasurable (fun q : SDEState d × (ℕ → SDEState d) =>
      f (eulerSeq b σ h q.1 q.2 k) - f x₀) :=
    ((hf.continuous.measurable.comp (measurable_eulerSeq b σ h H.hbm k)).sub_const _).stronglyMeasurable
  exact (hs.integral_prod_right' (ν := noiseLaw d h)).measurable

theorem phi0_bound (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d) (k : ℕ)
    (x : SDEState d) :
    |phi0 b σ h f x₀ k x - phi0 b σ h f x₀ k x₀|
      ≤ K * Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * ‖x - x₀‖ := by
  unfold phi0
  refine abs_integral_sub_le_const ((int_chain H hf x k).sub (integrable_const _))
    ((int_chain H hf x₀ k).sub (integrable_const _)) fun z => ?_
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_cancel_right]
  refine (lip_abs_le hf _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (coarse_contract (σ := σ) H x x₀ z k) K.2

theorem cov_level0 (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (m k : ℕ) :
    |∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) * (f (eulerSeq b σ h x₀ z (m + k)) - f x₀) ∂noiseLaw d h
        - (∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) ∂noiseLaw d h)
          * ∫ z, (f (eulerSeq b σ h x₀ z (m + k)) - f x₀) ∂noiseLaw d h|
      ≤ 5 * (K : ℝ) ^ 2 * Upsilon2Sq b σ α L x₀ * Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
  let Sm : (ℕ → SDEState d) → SDEState d := fun z => eulerSeq b σ h x₀ z m
  let Sn : (ℕ → SDEState d) → SDEState d := fun z => eulerSeq b σ h x₀ z (m + k)
  let Ψ : SDEState d → (ℕ → SDEState d) → SDEState d := fun x z' => eulerSeq b σ h x z' k
  let F : SDEState d → ℝ := fun x => f x - f x₀
  have hSm : ∀ z z', Sm (splice m z z') = Sm z := fun z z' =>
    eulerSeq_splice_le b σ h x₀ m z z' m le_rfl
  have hSn : ∀ z z', Sn (splice m z z') = Ψ (Sm z) z' := fun z z' =>
    eulerSeq_splice_add b σ h x₀ m z z' k
  obtain ⟨iM, bM⟩ := chain_moment0 (σ := σ) H hσ x₀ m
  have hmS : ∀ n, Measurable (fun z => eulerSeq b σ h x₀ z n) := fun n =>
    measurable_eulerSeq_z b σ h H.hbm x₀ n
  have hD : ∀ n, Measurable (fun z => f (eulerSeq b σ h x₀ z n) - f x₀) := fun n =>
    (hf.continuous.measurable.comp (hmS n)).sub_const _
  have hD2 : ∀ n, Integrable (fun z => (f (eulerSeq b σ h x₀ z n) - f x₀) ^ 2) (noiseLaw d h) ∧
      ∫ z, (f (eulerSeq b σ h x₀ z n) - f x₀) ^ 2 ∂noiseLaw d h
        ≤ (K : ℝ) ^ 2 * (5 * Upsilon2Sq b σ α L x₀) := fun n => by
    obtain ⟨iM, bM⟩ := chain_moment0 (σ := σ) H hσ x₀ n
    have hpt : ∀ z, (f (eulerSeq b σ h x₀ z n) - f x₀) ^ 2 ≤ (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ z n - x₀‖ ^ 2 :=
      fun z => by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (lip_abs_le hf _ _) 2
    have i2 := (iM.const_mul ((K : ℝ) ^ 2)).mono' ((hD n).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    refine ⟨i2, (integral_mono i2 (iM.const_mul _) hpt).trans ?_⟩
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left bM (by positivity)
  have hFG : Integrable (fun z => F (Sm z) * F (Sn z)) (noiseLaw d h) :=
    integrable_mul_of_sq (hD m).aestronglyMeasurable (hD (m + k)).aestronglyMeasurable
      (hD2 m).1 (hD2 (m + k)).1
  have hG : Integrable (fun z => F (Sn z)) (noiseLaw d h) :=
    integrable_of_sq (hD (m + k)).aestronglyMeasurable (hD2 (m + k)).1
  obtain ⟨e1, e2⟩ := integral_markov (gaussInc d h) m Sm Sn Ψ hSm hSn F F hFG hG
  have e1' : ∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) * (f (eulerSeq b σ h x₀ z (m + k)) - f x₀)
      ∂noiseLaw d h = ∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) * phi0 b σ h f x₀ k (Sm z) ∂noiseLaw d h :=
    e1
  have e2' : ∫ z, (f (eulerSeq b σ h x₀ z (m + k)) - f x₀) ∂noiseLaw d h
      = ∫ z, phi0 b σ h f x₀ k (Sm z) ∂noiseLaw d h := e2
  rw [e1', e2']
  set Υ := Upsilon2Sq b σ α L x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  set ek := Real.exp (-((α - h * L ^ 2 / 2) * h) * k) with hek
  have hek0 : 0 ≤ ek := (Real.exp_pos _).le
  have hφm : Measurable (fun z => phi0 b σ h f x₀ k (Sm z)) :=
    (measurable_phi0 (σ := σ) H hf x₀ k).comp (hmS m)
  have hgB : ∀ z, |phi0 b σ h f x₀ k (Sm z) - phi0 b σ h f x₀ k x₀|
      ≤ (K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖ := fun z => phi0_bound (σ := σ) H hf x₀ k _
  have iB : Integrable (fun z => ((K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖) ^ 2) (noiseLaw d h) := by
    simp_rw [mul_pow]; exact iM.const_mul _
  have bB : ∫ z, ((K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖) ^ 2 ∂noiseLaw d h
      ≤ (K : ℝ) ^ 2 * ek ^ 2 * (5 * Υ) := by
    simp_rw [mul_pow]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left bM (by positivity)
  have hφ2 : Integrable (fun z => phi0 b σ h f x₀ k (Sm z) ^ 2) (noiseLaw d h) := by
    have i1 : Integrable (fun z => 2 * ((K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖) ^ 2
        + 2 * phi0 b σ h f x₀ k x₀ ^ 2) (noiseLaw d h) :=
      (iB.const_mul 2).add (integrable_const _)
    refine i1.mono' (hφm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hgB z
    have h2 : (phi0 b σ h f x₀ k (Sm z) - phi0 b σ h f x₀ k x₀) ^ 2
        ≤ ((K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have := add_sq_le_two (phi0 b σ h f x₀ k (Sm z) - phi0 b σ h f x₀ k x₀) (phi0 b σ h f x₀ k x₀)
    rw [sub_add_cancel] at this
    linarith
  have cB := abs_cov_le _ (hD m).aestronglyMeasurable hφm.aestronglyMeasurable (hD2 m).1 hφ2 iB hgB
  refine cB.trans (sqrt_mul_sqrt_le (hD2 m).2 bB (by positivity) (by positivity)
    (by positivity : (0:ℝ) ≤ 5 * (K : ℝ) ^ 2 * Υ * ek) (le_of_eq (by ring)))

/-- Variance of the level-0 weighted sum: `Var(Σ w_n f(X_n)) ≤ 20 η (Σ w) K² Υ / (α h)`. -/
theorem var_level0 (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (N : ℕ) (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) :
    ∫ z, (∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ z n)
        - ∫ y, ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ y n) ∂noiseLaw d h) ^ 2 ∂noiseLaw d h
      ≤ 20 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * Upsilon2Sq b σ α L x₀ / (α * h) := by
  set a := α - h * L ^ 2 / 2 with ha
  set Υ := Upsilon2Sq b σ α L x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  -- shift by the constant f x₀
  have hint : ∀ n, Integrable (fun z => f (eulerSeq b σ h x₀ z n)) (noiseLaw d h) := fun n =>
    int_chain H hf x₀ n
  have hS : Integrable (fun y => ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ y n)) (noiseLaw d h) :=
    integrable_finsetSum _ fun n _ => (hint n).const_mul _
  have eq : ∀ z, ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ z n)
      - ∫ y, ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ y n) ∂noiseLaw d h
      = ∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ h x₀ z n) - f x₀)
      - ∫ y, ∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ h x₀ y n) - f x₀) ∂noiseLaw d h := by
    intro z
    have e1 : ∀ y, ∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ h x₀ y n) - f x₀)
        = ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ y n)
          - (∑ n ∈ Finset.range N, w n) * f x₀ := fun y => by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; congr 1; funext n; ring
    simp_rw [e1]
    rw [integral_sub hS (integrable_const _), integral_const]; simp
  simp_rw [eq]
  have hmS : ∀ n, Measurable (fun z => eulerSeq b σ h x₀ z n) := fun n =>
    measurable_eulerSeq_z b σ h H.hbm x₀ n
  have hD2 : ∀ n, Integrable (fun z => (f (eulerSeq b σ h x₀ z n) - f x₀) ^ 2) (noiseLaw d h) :=
    fun n => by
      obtain ⟨iM, -⟩ := chain_moment0 (σ := σ) H hσ x₀ n
      refine (iM.const_mul ((K : ℝ) ^ 2)).mono'
        (((hf.continuous.measurable.comp (hmS n)).sub_const _).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (lip_abs_le hf _ _) 2
  have hcov : ∀ m n, m ≤ n → |∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) * (f (eulerSeq b σ h x₀ z n) - f x₀)
      ∂noiseLaw d h - (∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) ∂noiseLaw d h)
        * ∫ z, (f (eulerSeq b σ h x₀ z n) - f x₀) ∂noiseLaw d h|
      ≤ 5 * (K : ℝ) ^ 2 * Υ * Real.exp (-(a * h) * ((n - m : ℕ) : ℝ)) := fun m n hmn => by
    have := cov_level0 (σ := σ) H hσ hf x₀ m (n - m)
    rw [Nat.add_sub_cancel' hmn] at this
    exact this
  have hv := var_wsum_le N (fun n z => f (eulerSeq b σ h x₀ z n) - f x₀)
    (fun n => ((hf.continuous.measurable.comp (hmS n)).sub_const _).aestronglyMeasurable)
    hD2 w η hw0 hwη (fun k => 5 * (K : ℝ) ^ 2 * Υ * Real.exp (-(a * h) * (k : ℝ)))
    (fun k => by have := (Real.exp_pos (-(a * h) * (k : ℝ))).le; positivity) hcov
  refine hv.trans ?_
  have ha0 : 3 * α / 4 ≤ a := by have := H.hL2; rw [ha]; linarith
  have hapos : 0 < a := by have := H.hα; linarith
  have hah0 : 0 < a * h := mul_pos hapos H.hh
  have hgs := geom_sum_exp_le (a * h) hah0 N
  rw [← Finset.mul_sum]
  have hη : 0 ≤ η := (hw0 0).trans (hwη 0)
  have hW : 0 ≤ ∑ n ∈ Finset.range N, w n := Finset.sum_nonneg fun n _ => hw0 n
  have hah1 : a * h ≤ 1 / 2 := by
    have := mul_le_mul H.hα1 H.hh1 H.hh.le zero_le_one
    have : a * h ≤ α * h := mul_le_mul_of_nonneg_right (by rw [ha]; nlinarith [H.L2pos, H.hh]) H.hh.le
    linarith
  have h1 : (1 + a * h) / (a * h) ≤ 2 / (α * h) := by
    rw [div_le_div_iff₀ hah0 (mul_pos H.hα H.hh)]
    have h0 : 0 < α * h := mul_pos H.hα H.hh
    have p1 : (1 + a * h) * (α * h) ≤ (3 / 2) * (α * h) :=
      mul_le_mul_of_nonneg_right (by linarith) h0.le
    have p2 : 3 * α / 4 * h ≤ a * h := mul_le_mul_of_nonneg_right ha0 H.hh.le
    nlinarith
  have hP : 0 ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * (5 * (K : ℝ) ^ 2 * Υ) := by positivity
  calc 2 * η * (∑ n ∈ Finset.range N, w n) * (5 * (K : ℝ) ^ 2 * Υ
        * ∑ i ∈ Finset.range N, Real.exp (-(a * h) * (i : ℝ)))
      = 2 * η * (∑ n ∈ Finset.range N, w n) * (5 * (K : ℝ) ^ 2 * Υ)
        * ∑ i ∈ Finset.range N, Real.exp (-(a * h) * (i : ℝ)) := by ring
    _ ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * (5 * (K : ℝ) ^ 2 * Υ) * (2 / (α * h)) :=
        mul_le_mul_of_nonneg_left (hgs.trans h1) hP
    _ = _ := by ring

end level0

end

section
open MeasureTheory

/-- Weight of the index `n` in the time average over `[τ, T]` with grid step `h`. -/
noncomputable def stepW (h τ T : ℝ) (n : ℕ) : ℝ :=
  ∫ s in τ..T, (if ⌊s / h⌋₊ = n then (1 : ℝ) else 0)

theorem measurable_floor_div (h : ℝ) : Measurable (fun s : ℝ => ⌊s / h⌋₊) :=
  Nat.measurable_floor.comp (measurable_id.div_const h)

theorem intervalIntegrable_ind (h τ T : ℝ) (n : ℕ) :
    IntervalIntegrable (fun s : ℝ => if ⌊s / h⌋₊ = n then (1 : ℝ) else 0) volume τ T := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ (Filter.Eventually.of_forall fun s => ?_)
  · refine (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
    exact measurable_floor_div h (measurableSet_singleton n)
  · simp only; split_ifs <;> simp

/-- A time integral of a function of `⌊s/h⌋` is a weighted sum. -/
theorem step_integral (g : ℕ → ℝ) {h τ T : ℝ} (hh : 0 < h) (hτT : τ ≤ T) :
    ∫ s in τ..T, g ⌊s / h⌋₊
      = ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * g n := by
  set N := ⌊T / h⌋₊ + 1 with hN
  have hpt : ∀ s ∈ Set.uIcc τ T, g ⌊s / h⌋₊
      = ∑ n ∈ Finset.range N, (if ⌊s / h⌋₊ = n then (1 : ℝ) else 0) * g n := by
    intro s hs
    rw [Set.uIcc_of_le hτT] at hs
    have hlt : ⌊s / h⌋₊ < N := by
      rw [hN, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right hs.2 hh.le)
    rw [Finset.sum_eq_single ⌊s / h⌋₊]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hn; exact absurd (Finset.mem_range.2 hlt) hn
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_mul_const]; rfl
  · intro n _
    exact (intervalIntegrable_ind h τ T n).mul_const _

theorem stepW_nonneg {h τ T : ℝ} (hτT : τ ≤ T) (n : ℕ) : 0 ≤ stepW h τ T n :=
  intervalIntegral.integral_nonneg hτT fun s _ => by split_ifs <;> norm_num

theorem stepW_le {h τ T : ℝ} (hh : 0 < h) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (n : ℕ) :
    stepW h τ T n ≤ h := by
  unfold stepW
  rw [intervalIntegral.integral_of_le hτT]
  have e : (fun s : ℝ => if ⌊s / h⌋₊ = n then (1 : ℝ) else 0)
      = Set.indicator {s : ℝ | ⌊s / h⌋₊ = n} (fun _ => (1 : ℝ)) := by
    funext s; simp [Set.indicator_apply]
  have hms : MeasurableSet {s : ℝ | ⌊s / h⌋₊ = n} := measurable_floor_div h (measurableSet_singleton n)
  rw [e, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one]
  have hsub : Set.Ioc τ T ∩ {s : ℝ | ⌊s / h⌋₊ = n} ⊆ Set.Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h) := by
    rintro s ⟨⟨hs1, -⟩, hs2⟩
    have hs0 : 0 ≤ s / h := div_nonneg (by linarith) hh.le
    simp only [Set.mem_setOf_eq] at hs2
    have h1 := Nat.floor_le hs0
    have h2 := Nat.lt_floor_add_one (s / h)
    rw [hs2] at h1 h2
    constructor
    · rw [← le_div_iff₀ hh]; exact h1
    · rw [← div_lt_iff₀ hh]; exact h2
  rw [Measure.real, Measure.restrict_apply hms, Set.inter_comm]
  have hfin : volume (Set.Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h)) ≠ ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  calc (volume (Set.Ioc τ T ∩ {s : ℝ | ⌊s / h⌋₊ = n})).toReal
      ≤ (volume (Set.Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h))).toReal :=
        ENNReal.toReal_mono hfin (measure_mono hsub)
    _ = h := by rw [Real.volume_Ico, ENNReal.toReal_ofReal (by nlinarith)]; ring

theorem sum_stepW {h τ T : ℝ} (hh : 0 < h) (hτT : τ ≤ T) :
    ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n = T - τ := by
  have := step_integral (fun _ => (1 : ℝ)) hh hτT
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- Transient sum: `Σ w_n e^{−a h n} ≤ e^{a h} e^{−a τ} / a`. -/
theorem sum_stepW_exp_le {h τ T a : ℝ} (hh : 0 < h) (hτT : τ ≤ T) (ha : 0 < a) :
    ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * Real.exp (-(a * h) * n)
      ≤ Real.exp (a * h) * Real.exp (-(a * τ)) / a := by
  rw [← step_integral (fun n => Real.exp (-(a * h) * n)) hh hτT]
  have hle : ∀ s : ℝ, Real.exp (-(a * h) * (⌊s / h⌋₊ : ℝ))
      ≤ Real.exp (a * h) * Real.exp (-a * s) := by
    intro s
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : s / h < ⌊s / h⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : s < ((⌊s / h⌋₊ : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at h1
    nlinarith
  have hi1 : IntervalIntegrable (fun s => Real.exp (a * h) * Real.exp (-a * s)) volume τ T :=
    (by fun_prop : Continuous fun s => Real.exp (a * h) * Real.exp (-a * s)).intervalIntegrable _ _
  have hmf : Measurable (fun s : ℝ => ((⌊s / h⌋₊ : ℕ) : ℝ)) :=
    measurable_from_nat.comp (measurable_floor_div h)
  have hi0 : IntervalIntegrable (fun s : ℝ => Real.exp (-(a * h) * (⌊s / h⌋₊ : ℝ))) volume τ T := by
    refine hi1.mono_fun' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · exact (Real.measurable_exp.comp (measurable_const.mul hmf)).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle s
  refine (intervalIntegral.integral_mono_on hτT hi0 hi1 fun s _ => hle s).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hexp : ∫ s in τ..T, Real.exp (-a * s) = (Real.exp (-(a * τ)) - Real.exp (-(a * T))) / a := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by linarith : -a ≠ 0),
      integral_exp, smul_eq_mul]
    field_simp; ring_nf
  rw [hexp, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ ha.le
  have := Real.exp_pos (-(a * T))
  have := Real.exp_pos (a * h)
  nlinarith

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz

section avg
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ} {f : SDEState d → ℝ} {K : ℝ≥0}

/-- Level-`r` time average on the canonical space (coarse step `h`, fine step `h/2`). -/
noncomputable def levAvg (b : SDEState d → SDEState d) (σ : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (h τ T : ℝ) (z : ℕ → SDEState d) : ℝ :=
  (T - τ)⁻¹ * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * levD b σ h f x₀ n z

/-- Level-`0` time average on the canonical space (step `h`). -/
noncomputable def lev0Avg (b : SDEState d → SDEState d) (σ : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (h τ T : ℝ) (z : ℕ → SDEState d) : ℝ :=
  (T - τ)⁻¹ * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * f (eulerSeq b σ h x₀ z n)

theorem var_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (c : ℝ) (S : Ω → ℝ) :
    ∫ z, (c * S z - ∫ y, c * S y ∂μ) ^ 2 ∂μ = c ^ 2 * ∫ z, (S z - ∫ y, S y ∂μ) ^ 2 ∂μ := by
  rw [← integral_const_mul]
  congr 1; funext z
  rw [integral_const_mul]; ring

theorem var_levAvg (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    ∫ z, (levAvg b σ f x₀ h τ T z - ∫ y, levAvg b σ f x₀ h τ T y ∂noiseLaw d (h / 2)) ^ 2
        ∂noiseLaw d (h / 2)
      ≤ 46 * h * (K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1
        * (4 + 2 * Real.log (1 / h)) / (α * (T - τ)) := by
  unfold levAvg
  rw [var_const_mul]
  have hv := var_level (σ := σ) H hσ hf x₀ (⌊T / h⌋₊ + 1) (stepW h τ T) h
    (fun n => stepW_nonneg hτT.le n) (fun n => stepW_le H.hh hτ hτT.le n)
  rw [sum_stepW H.hh hτT.le] at hv
  have hTτ : 0 < T - τ := by linarith
  have hc : 0 ≤ (T - τ)⁻¹ ^ 2 := sq_nonneg _
  refine (mul_le_mul_of_nonneg_left hv hc).trans (le_of_eq ?_)
  field_simp

theorem var_lev0Avg (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    ∫ z, (lev0Avg b σ f x₀ h τ T z - ∫ y, lev0Avg b σ f x₀ h τ T y ∂noiseLaw d h) ^ 2 ∂noiseLaw d h
      ≤ 20 * (K : ℝ) ^ 2 * Upsilon2Sq b σ α L x₀ / (α * (T - τ)) := by
  unfold lev0Avg
  rw [var_const_mul]
  have hv := var_level0 (σ := σ) H hσ hf x₀ (⌊T / h⌋₊ + 1) (stepW h τ T) h
    (fun n => stepW_nonneg hτT.le n) (fun n => stepW_le H.hh hτ hτT.le n)
  rw [sum_stepW H.hh hτT.le] at hv
  have hTτ : 0 < T - τ := by linarith
  have hc : 0 ≤ (T - τ)⁻¹ ^ 2 := sq_nonneg _
  refine (mul_le_mul_of_nonneg_left hv hc).trans (le_of_eq ?_)
  have := H.hh; have := H.hα
  field_simp

/-- Crude second-moment bound for a level average (used at the finest level). -/
theorem sq_levAvg (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    Integrable (fun z => levAvg b σ f x₀ h τ T z ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, levAvg b σ f x₀ h τ T z ^ 2 ∂noiseLaw d (h / 2)
      ≤ (K : ℝ) ^ 2 * (h ^ 2 * (L ^ 2 / α) ^ 2) * (5 * Upsilon2Sq b σ α L x₀) := by
  set N := ⌊T / h⌋₊ + 1
  have hTτ : 0 < T - τ := by linarith
  set p : ℕ → ℝ := fun n => (T - τ)⁻¹ * stepW h τ T n with hp
  have hp0 : ∀ n ∈ Finset.range N, 0 ≤ p n := fun n _ => mul_nonneg (by positivity) (stepW_nonneg hτT.le n)
  have hp1 : ∑ n ∈ Finset.range N, p n = 1 := by
    rw [← Finset.mul_sum, sum_stepW H.hh hτT.le]; field_simp
  have e : ∀ z, levAvg b σ f x₀ h τ T z = ∑ n ∈ Finset.range N, p n * levD b σ h f x₀ n z := by
    intro z; unfold levAvg; rw [Finset.mul_sum]; congr 1; funext n; rw [hp]; ring
  have hJ : ∀ z, levAvg b σ f x₀ h τ T z ^ 2 ≤ ∑ n ∈ Finset.range N, p n * levD b σ h f x₀ n z ^ 2 := by
    intro z; rw [e]
    have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le hp0 hp1 (p := fun n => levD b σ h f x₀ n z)
      (fun n _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  have hm : ∀ n, Measurable (levD b σ h f x₀ n) := fun n => (levD_props (σ := σ) H hσ hf x₀ n).1
  have hi : Integrable (fun z => ∑ n ∈ Finset.range N, p n * levD b σ h f x₀ n z ^ 2) (noiseLaw d (h / 2)) :=
    integrable_finsetSum _ fun n _ => (levD_props (σ := σ) H hσ hf x₀ n).2.1.const_mul _
  have hmA : Measurable (fun z => levAvg b σ f x₀ h τ T z ^ 2) := by
    have : (fun z => levAvg b σ f x₀ h τ T z ^ 2)
        = fun z => (∑ n ∈ Finset.range N, p n * levD b σ h f x₀ n z) ^ 2 := funext fun z => by rw [e]
    rw [this]
    exact (Finset.measurable_sum _ fun n _ => (hm n).const_mul _).pow_const 2
  have iA : Integrable (fun z => levAvg b σ f x₀ h τ T z ^ 2) (noiseLaw d (h / 2)) :=
    hi.mono' hmA.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hJ z)
  refine ⟨iA, (integral_mono iA hi hJ).trans ?_⟩
  rw [integral_finsetSum _ fun n _ => (levD_props (σ := σ) H hσ hf x₀ n).2.1.const_mul _]
  calc ∑ n ∈ Finset.range N, ∫ z, p n * levD b σ h f x₀ n z ^ 2 ∂noiseLaw d (h / 2)
      ≤ ∑ n ∈ Finset.range N, p n * ((K : ℝ) ^ 2 * (h ^ 2 * (L ^ 2 / α) ^ 2) * (5 * Upsilon2Sq b σ α L x₀)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (levD_props (σ := σ) H hσ hf x₀ n).2.2 (hp0 n hn)
    _ = _ := by rw [← Finset.sum_mul, hp1, one_mul]

end avg

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

section diff
variable {Ω : Type*} {d : ℕ} {b : SDEState d → SDEState d} {L α σ : ℝ}

theorem continuous_sol_path {W : ℝ≥0 → Ω → SDEState d} {x : SDEState d}
    {X : ℝ≥0 → Ω → SDEState d} (hX : IsAddSolution b σ W x X) (ω : Ω) :
    Continuous (fun s : ℝ => X s.toNNReal ω) :=
  (hX.1 ω).comp continuous_real_toNNReal

/-- Pathwise contraction of the additive diffusion: two solutions driven by the same path satisfy
`|X^x_t − X^y_t| ≤ e^{−α t}|x − y|`. -/
theorem sol_contract (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) {W : ℝ≥0 → Ω → SDEState d} {x y : SDEState d}
    {X Y : ℝ≥0 → Ω → SDEState d} (hX : IsAddSolution b σ W x X) (hY : IsAddSolution b σ W y Y)
    (ω : Ω) (t : ℝ≥0) :
    ‖X t ω - Y t ω‖ ≤ Real.exp (-α * t) * ‖x - y‖ := by
  have hbc : Continuous b := continuous_of_normLip b hLip
  set g : ℝ → SDEState d := fun r => b (X r.toNNReal ω) - b (Y r.toNNReal ω) with hg
  have hgc : Continuous g :=
    (hbc.comp (continuous_sol_path hX ω)).sub (hbc.comp (continuous_sol_path hY ω))
  set v : ℝ → SDEState d := fun s => (x - y) + ∫ r in (0 : ℝ)..s, g r with hv
  have hvd : ∀ s, HasDerivAt v (g s) s := fun s =>
    ((hgc.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add (x - y)
  have hvu : ∀ s : ℝ, 0 ≤ s → v s = X s.toNNReal ω - Y s.toNNReal ω := fun s hs => by
    have e1 := hX.2 ω s.toNNReal
    have e2 := hY.2 ω s.toNNReal
    rw [Real.coe_toNNReal _ hs] at e1 e2
    rw [e1, e2, hv]
    simp only [hg]
    rw [intervalIntegral.integral_sub]
    · abel
    · exact (hbc.comp (continuous_sol_path hX ω)).intervalIntegrable _ _
    · exact (hbc.comp (continuous_sol_path hY ω)).intervalIntegrable _ _
  set φ : ℝ → ℝ := fun s => Real.exp (2 * α * s) * ‖v s‖ ^ 2 with hφ
  have hφd : ∀ s, HasDerivAt φ (Real.exp (2 * α * s) * (2 * α) * ‖v s‖ ^ 2
      + Real.exp (2 * α * s) * (2 * inner ℝ (v s) (g s))) s := fun s => by
    have h1 : HasDerivAt (fun s => Real.exp (2 * α * s)) (Real.exp (2 * α * s) * (2 * α)) s := by
      have := ((hasDerivAt_id s).const_mul (2 * α)).exp
      simpa [mul_comm] using this
    have h2 : HasDerivAt (fun s => ‖v s‖ ^ 2) (2 * inner ℝ (v s) (g s)) s := by
      have := (hvd s).norm_sq
      simpa using this
    exact h1.mul h2
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (fun s _ => (hφd s).continuousAt.continuousWithinAt)
    · exact fun s _ => (hφd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici, Set.mem_Ioi] at hs
      rw [(hφd s).deriv]
      have hin : inner ℝ (v s) (g s) ≤ -α * ‖v s‖ ^ 2 := by
        rw [hvu s hs.le, hg]
        have := hC (Y s.toNNReal ω) (X s.toNNReal ω)
        rw [real_inner_comm, norm_sub_rev] at this
        exact this
      have he := Real.exp_pos (2 * α * s)
      nlinarith [mul_le_mul_of_nonneg_left hin he.le]
  have ht : φ (t : ℝ) ≤ φ 0 :=
    hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (NNReal.coe_nonneg t)) (NNReal.coe_nonneg t)
  simp only [hφ, mul_zero, Real.exp_zero, one_mul] at ht
  have hv0 : v 0 = x - y := by simp [hv]
  rw [hv0, hvu (t : ℝ) (NNReal.coe_nonneg t), Real.toNNReal_coe] at ht
  -- ht : exp(2αt)‖X−Y‖² ≤ ‖x−y‖²
  have he := Real.exp_pos (2 * α * t)
  have key : ‖X t ω - Y t ω‖ ^ 2 ≤ (Real.exp (-α * t) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have e : Real.exp (((2 : ℕ) : ℝ) * (-α * t)) = (Real.exp (2 * α * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; push_cast; ring
    rw [e, inv_mul_eq_div, le_div_iff₀ he]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key

theorem eulerChain_succ' (x : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (γ : ℝ) (n : ℕ) (ω : Ω) :
    eulerChain b σ γ x W (n + 1) ω = eulerChain b σ γ x W n ω + γ • b (eulerChain b σ γ x W n ω)
      + σ • (W (((n + 1 : ℕ) : ℝ) * γ).toNNReal ω - W (((n : ℕ) : ℝ) * γ).toNNReal ω) := rfl

/-- Increment of a solution over a time interval. -/
theorem sol_incr {W : ℝ≥0 → Ω → SDEState d} {x : SDEState d} {X : ℝ≥0 → Ω → SDEState d}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hX : IsAddSolution b σ W x X) (ω : Ω)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X t.toNNReal ω - X s.toNNReal ω
      = (∫ r in s..t, b (X r.toNNReal ω)) + σ • (W t.toNNReal ω - W s.toNNReal ω) := by
  have hbc : Continuous b := continuous_of_normLip b hLip
  have e1 := hX.2 ω t.toNNReal
  have e2 := hX.2 ω s.toNNReal
  rw [Real.coe_toNNReal _ ht] at e1
  rw [Real.coe_toNNReal _ hs] at e2
  have hi : ∀ a c : ℝ, IntervalIntegrable (fun r => b (X r.toNNReal ω)) volume a c := fun a c =>
    (hbc.comp (continuous_sol_path hX ω)).intervalIntegrable _ _
  rw [e1, e2, ← intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s), smul_sub]
  abel

/-- Pathwise Euler error against the solution (additive noise, `W₀ = 0`): if the solution moves
by at most `δ` within each step, the Euler error after `n` steps is at most `((1+γL)^n − 1) δ`. -/
theorem euler_sol_err (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {W : ℝ≥0 → Ω → SDEState d} {x : SDEState d} {X : ℝ≥0 → Ω → SDEState d}
    (hX : IsAddSolution b σ W x X) (ω : Ω) (hW0 : W 0 ω = 0) {γ : ℝ} (hγ : 0 < γ) {δ : ℝ}
    (n : ℕ) (hδ : ∀ j < n, ∀ r ∈ Set.Icc ((j : ℝ) * γ) (((j : ℝ) + 1) * γ),
      ‖X ((j : ℝ) * γ).toNNReal ω - X r.toNNReal ω‖ ≤ δ) :
    ‖eulerChain b σ γ x W n ω - X ((n : ℝ) * γ).toNNReal ω‖ ≤ ((1 + γ * L) ^ n - 1) * δ := by
  have hbc : Continuous b := continuous_of_normLip b hLip
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, zero_mul, CharP.cast_eq_zero, Real.toNNReal_zero]
    have e := hX.2 ω 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, zero_add, hW0, smul_zero,
      add_zero] at e
    show ‖x - X 0 ω‖ ≤ 0
    rw [e, sub_self, norm_zero]
  | succ n ih =>
    have ih' := ih (fun j hj => hδ j (by omega))
    have hδ0 : 0 ≤ δ := by
      have := hδ n (by omega) ((n : ℝ) * γ) ⟨le_rfl, by nlinarith⟩
      exact (norm_nonneg _).trans this
    set a := (n : ℝ) * γ with ha
    have ha0 : 0 ≤ a := by positivity
    have hc : ((n + 1 : ℕ) : ℝ) * γ = a + γ := by push_cast; ring
    rw [eulerChain_succ', hc]
    have hinc := sol_incr (σ := σ) hLip hX ω a (a + γ) ha0 (by linarith)
    have hint : (∫ r in a..(a + γ), b (X r.toNNReal ω))
        = γ • b (X a.toNNReal ω) - ∫ r in a..(a + γ), (b (X a.toNNReal ω) - b (X r.toNNReal ω)) := by
      rw [intervalIntegral.integral_sub (f := fun _ => b (X a.toNNReal ω))
        (g := fun r => b (X r.toNNReal ω)) intervalIntegrable_const
        ((hbc.comp (continuous_sol_path hX ω)).intervalIntegrable _ _),
        intervalIntegral.integral_const, show a + γ - a = γ by ring]
      abel
    have e : eulerChain b σ γ x W n ω + γ • b (eulerChain b σ γ x W n ω)
        + σ • (W (a + γ).toNNReal ω - W a.toNNReal ω) - X (a + γ).toNNReal ω
        = (eulerChain b σ γ x W n ω - X a.toNNReal ω)
          + γ • (b (eulerChain b σ γ x W n ω) - b (X a.toNNReal ω))
          + ∫ r in a..(a + γ), (b (X a.toNNReal ω) - b (X r.toNNReal ω)) := by
      have : X (a + γ).toNNReal ω = X a.toNNReal ω + ((∫ r in a..(a + γ), b (X r.toNNReal ω))
          + σ • (W (a + γ).toNNReal ω - W a.toNNReal ω)) := by rw [← hinc]; abel
      rw [this, hint]
      generalize (∫ r in a..(a + γ), (b (X a.toNNReal ω) - b (X r.toNNReal ω))) = I
      simp only [smul_sub]
      abel
    rw [e]
    have hI : ‖∫ r in a..(a + γ), (b (X a.toNNReal ω) - b (X r.toNNReal ω))‖ ≤ L * δ * |a + γ - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [Set.uIoc_of_le (by linarith)] at hr
      refine (hLip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      have h2 := hr.2
      exact hδ n (by omega) r ⟨hr.1.le, by
        linarith [show ((n : ℝ) + 1) * γ = (n : ℝ) * γ + γ by ring]⟩
    rw [show a + γ - a = γ by ring, abs_of_pos hγ] at hI
    have hB : ‖γ • (b (eulerChain b σ γ x W n ω) - b (X a.toNNReal ω))‖
        ≤ γ * (L * ‖eulerChain b σ γ x W n ω - X a.toNNReal ω‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left (hLip _ _) hγ.le
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hI).trans ?_)
    have hp : 1 ≤ (1 + γ * L) ^ n := one_le_pow₀ (by nlinarith)
    have key : ‖eulerChain b σ γ x W n ω - X a.toNNReal ω‖ * (1 + γ * L) + L * δ * γ
        ≤ ((1 + γ * L) ^ (n + 1) - 1) * δ := by
      have := mul_le_mul_of_nonneg_right ih' (by nlinarith : (0:ℝ) ≤ 1 + γ * L)
      rw [pow_succ]; nlinarith
    nlinarith

/-- Pathwise convergence of the Euler scheme to the solution along dyadic refinements of a grid. -/
theorem euler_tendsto_sol (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {W : ℝ≥0 → Ω → SDEState d} {x : SDEState d} {X : ℝ≥0 → Ω → SDEState d}
    (hX : IsAddSolution b σ W x X) (ω : Ω) (hW0 : W 0 ω = 0) {h₀ : ℝ} (hh₀ : 0 < h₀) (n₀ : ℕ) :
    Filter.Tendsto (fun k : ℕ => eulerChain b σ (h₀ / 2 ^ k) x W (2 ^ k * n₀) ω) Filter.atTop
      (nhds (X ((n₀ : ℝ) * h₀).toNNReal ω)) := by
  set T := (n₀ : ℝ) * h₀ with hT
  have hT0 : 0 ≤ T := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c := Real.exp (T * L) with hc
  have hc1 : 1 ≤ c := Real.one_le_exp (by positivity)
  set ε' := ε / (2 * c) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hu := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
    (continuous_sol_path hX ω).continuousOn
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 hu ε' hε'0
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (h₀ / δ)
  refine ⟨K₀, fun k hk => ?_⟩
  set γ := h₀ / 2 ^ k with hγ
  have hγ0 : 0 < γ := by positivity
  have h2k : (K₀ : ℝ) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    have : (K₀ : ℝ) ≤ k := by exact_mod_cast hk
    have : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hγδ : γ < δ := by
    rw [hγ, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hK₀
    nlinarith
  have hN : ((2 ^ k * n₀ : ℕ) : ℝ) * γ = T := by
    rw [hγ, hT]; push_cast; field_simp
  have herr := euler_sol_err (σ := σ) hLip hL hX ω hW0 hγ0 (δ := ε') (2 ^ k * n₀) (by
    intro j hj r hr
    have hj' : ((j : ℝ) + 1) * γ ≤ T := by
      rw [← hN]
      have : (j : ℝ) + 1 ≤ ((2 ^ k * n₀ : ℕ) : ℝ) := by exact_mod_cast hj
      nlinarith
    have hj0 : 0 ≤ (j : ℝ) * γ := by positivity
    have := hδu ((j : ℝ) * γ) ⟨hj0, by nlinarith⟩ r ⟨by linarith [hr.1], by linarith [hr.2]⟩ (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.1])]
      have : r - (j : ℝ) * γ ≤ γ := by nlinarith [hr.2]
      linarith)
    rw [dist_eq_norm] at this
    exact this.le)
  rw [hN] at herr
  rw [dist_eq_norm]
  have hpow : (1 + γ * L) ^ (2 ^ k * n₀) ≤ c := by
    calc (1 + γ * L) ^ (2 ^ k * n₀) ≤ Real.exp (γ * L) ^ (2 ^ k * n₀) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (γ * L)]) _
      _ = c := by
          rw [← Real.exp_nat_mul, hc]; congr 1
          rw [← hN]; ring
  calc _ ≤ ((1 + γ * L) ^ (2 ^ k * n₀) - 1) * ε' := herr
    _ ≤ c * ε' := mul_le_mul_of_nonneg_right (by linarith) hε'0.le
    _ = ε / 2 := by rw [hε']; field_simp
    _ < ε := by linarith

end diff

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

section transfer
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

/-- Grid increments of a path. -/
def incr (W : ℝ≥0 → Ω → SDEState d) (h : ℝ) (ω : Ω) : ℕ → SDEState d := fun k =>
  W (((k + 1 : ℕ) : ℝ) * h).toNNReal ω - W (((k : ℕ) : ℝ) * h).toNNReal ω

theorem eulerChain_eq_incr (x : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (n : ℕ) (ω : Ω) :
    eulerChain b σ h x W n ω = eulerSeq b σ h x (incr W h ω) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eulerChain]; dsimp only; rw [ih]; rfl

theorem incr_eq_pairN (W : ℝ≥0 → Ω → SDEState d) (γ : ℝ) (ω : Ω) :
    incr W γ ω = pairN (incr W (γ / 2) ω) := by
  funext k
  simp only [incr, pairN]
  have e1 : ((k + 1 : ℕ) : ℝ) * γ = ((2 * k + 1 + 1 : ℕ) : ℝ) * (γ / 2) := by push_cast; ring
  have e2 : ((k : ℕ) : ℝ) * γ = ((2 * k : ℕ) : ℝ) * (γ / 2) := by push_cast; ring
  rw [e1, e2]; abel

theorem measurable_incr {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (γ : ℝ) : Measurable (incr W γ) :=
  measurable_pi_lambda _ fun _ => (hW.1 _).sub (hW.1 _)

theorem map_incr {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {γ : ℝ} (hγ : 0 < γ) : P.map (incr W γ) = noiseLaw d γ :=
  brownian_grid_increments_iid P W hW γ hγ

theorem integral_incr {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {γ : ℝ} (hγ : 0 < γ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : (ℕ → SDEState d) → E) (hΦ : AEStronglyMeasurable Φ (noiseLaw d γ)) :
    ∫ ω, Φ (incr W γ ω) ∂P = ∫ z, Φ z ∂noiseLaw d γ := by
  rw [← map_incr hW hγ] at hΦ ⊢
  rw [integral_map (measurable_incr hW γ).aemeasurable hΦ]

theorem integrable_incr {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {γ : ℝ} (hγ : 0 < γ) {E : Type*} [NormedAddCommGroup E]
    (Φ : (ℕ → SDEState d) → E) (hΦm : AEStronglyMeasurable Φ (noiseLaw d γ))
    (hΦ : Integrable Φ (noiseLaw d γ)) :
    Integrable (fun ω => Φ (incr W γ ω)) P := by
  rw [← map_incr hW hγ] at hΦ hΦm
  exact (integrable_map_measure hΦm (measurable_incr hW γ).aemeasurable).1 hΦ

theorem measurable_eulerChain {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (hbm : Measurable b) (x : SDEState d) (n : ℕ) :
    Measurable (eulerChain b σ h x W n) := by
  have : eulerChain b σ h x W n = fun ω => eulerSeq b σ h x (incr W h ω) n :=
    funext fun ω => eulerChain_eq_incr x W n ω
  rw [this]
  exact (measurable_eulerSeq_z b σ h hbm x n).comp (measurable_incr hW h)

/-- Confluence on the probability space: coarse step `h` versus fine step `h/2`, same path. -/
theorem confl_omega {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (n : ℕ) :
    Integrable (fun ω => ‖eulerChain b σ h x₀ W n ω - eulerChain b σ (h / 2) x₀ W (2 * n) ω‖ ^ 2) P ∧
    ∫ ω, ‖eulerChain b σ h x₀ W n ω - eulerChain b σ (h / 2) x₀ W (2 * n) ω‖ ^ 2 ∂P
      ≤ h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀)) := by
  obtain ⟨ic, bc⟩ := confl_int (σ := σ) H hσ x₀ x₀ n
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at bc
  have e : ∀ ω, ‖eulerChain b σ h x₀ W n ω - eulerChain b σ (h / 2) x₀ W (2 * n) ω‖ ^ 2
      = (fun z => ‖eulerSeq b σ h x₀ (pairN z) n - eulerSeq b σ (h / 2) x₀ z (2 * n)‖ ^ 2)
        (incr W (h / 2) ω) := fun ω => by
    simp only
    rw [eulerChain_eq_incr, eulerChain_eq_incr, incr_eq_pairN W h ω]
  simp_rw [e]
  have hm : AEStronglyMeasurable (fun z => ‖eulerSeq b σ h x₀ (pairN z) n
      - eulerSeq b σ (h / 2) x₀ z (2 * n)‖ ^ 2) (noiseLaw d (h / 2)) :=
    (((measurable_coarse H x₀ n).sub (measurable_fine H x₀ (2 * n))).norm.pow_const 2).aestronglyMeasurable
  have hh2 : 0 < h / 2 := by linarith [H.hh]
  refine ⟨integrable_incr hW hh2 _ hm ic, ?_⟩
  rw [integral_incr hW hh2 _ hm]
  exact bc

end transfer

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz

section strong
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

theorem LHyp.scale (H : LHyp b L α h) (k : ℕ) : LHyp b L α (h / 2 ^ k) := by
  induction k with
  | zero => simpa using H
  | succ k ih => rw [pow_succ, ← div_div]; exact ih.half

theorem W0_ae {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) :
    ∀ᵐ ω ∂P, W 0 ω = 0 := by
  have : ∀ᵐ ω ∂P, ∀ i, W 0 ω i = 0 :=
    ae_all_iff.2 fun i => (hW.2.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [this] with ω hω
  ext i; simpa using hω i

theorem eLpNorm_two_le_of_integral {P : Measure Ω} {f : Ω → SDEState d}
    (hi : Integrable (fun ω => ‖f ω‖ ^ 2) P) {M : ℝ} (hM : ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ M) :
    eLpNorm f 2 P ≤ ENNReal.ofReal (Real.sqrt M) := by
  have hM0 : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans hM
  have hl : ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂P ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hM
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have e : ∀ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖f x‖ ^ 2) := fun x => by
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num)]
    norm_cast
  simp_rw [e]
  calc (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂P) ^ (1 / (2 : ℝ≥0∞).toReal)
      ≤ (ENNReal.ofReal M) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.rpow_le_rpow hl (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt M) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM0 (by norm_num), Real.sqrt_eq_rpow]
        norm_num

/-- Strong error of the Euler scheme against the diffusion at grid times (via Fatou and the
telescoped confluence bound): `‖X̄^h_n − X_{nh}‖₂ ≤ 2 h λ √(5Υ)`. -/
theorem strong_err {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d)
    {X : ℝ≥0 → Ω → SDEState d} (hX : IsAddSolution b σ W x₀ X) (n : ℕ) :
    eLpNorm (fun ω => eulerChain b σ h x₀ W n ω - X ((n : ℝ) * h).toNNReal ω) 2 P
      ≤ ENNReal.ofReal (2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))) := by
  set c := (L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀) with hc
  have hc0 : 0 ≤ c := by have := H.hα; positivity
  set E : ℕ → Ω → SDEState d := fun k => eulerChain b σ (h / 2 ^ k) x₀ W (2 ^ k * n) with hE
  have hEm : ∀ k, Measurable (E k) := fun k => measurable_eulerChain hW H.hbm x₀ _
  have hstep : ∀ k, eLpNorm (fun ω => E k ω - E (k + 1) ω) 2 P ≤ ENNReal.ofReal (h / 2 ^ k * c) := by
    intro k
    obtain ⟨i, bnd⟩ := confl_omega (σ := σ) hW (H.scale k) hσ x₀ (2 ^ k * n)
    have e1 : h / 2 ^ k / 2 = h / 2 ^ (k + 1) := by rw [pow_succ, div_div]
    have e2 : 2 * (2 ^ k * n) = 2 ^ (k + 1) * n := by ring
    rw [e1, e2] at i bnd
    refine (eLpNorm_two_le_of_integral i bnd).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hU : 0 ≤ 5 * Upsilon2Sq b σ α L x₀ := by
      have := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1; linarith
    have hk : 0 ≤ h / 2 ^ k := by have := H.hh; positivity
    rw [show (h / 2 ^ k) ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀))
        = (h / 2 ^ k * (L ^ 2 / α)) ^ 2 * (5 * Upsilon2Sq b σ α L x₀) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by have := H.hα; positivity), hc]
    ring
  have htele : ∀ k, eLpNorm (fun ω => E 0 ω - E k ω) 2 P
      ≤ ENNReal.ofReal (2 * h * c * (1 - (1 / 2) ^ k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (fun ω => E 0 ω - E (k + 1) ω) = (fun ω => E 0 ω - E k ω) + (fun ω => E k ω - E (k + 1) ω) := by
        funext ω; simp
      rw [e]
      refine (eLpNorm_add_le ((hEm 0).sub (hEm k)).aestronglyMeasurable
        ((hEm k).sub (hEm (k + 1))).aestronglyMeasurable (by norm_num)).trans ?_
      refine (add_le_add ih (hstep k)).trans ?_
      have h1 : 0 ≤ 2 * h * c * (1 - (1 / 2) ^ k) := by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have := H.hh; have : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
        positivity
      have h2 : 0 ≤ h / 2 ^ k * c := by have := H.hh; positivity
      rw [← ENNReal.ofReal_add h1 h2]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp only [one_div_pow, pow_succ]; field_simp; ring
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k => E 0 ω - E k ω) atTop
      (𝓝 (E 0 ω - X ((n : ℝ) * h).toNNReal ω)) := by
    filter_upwards [W0_ae hW] with ω hω
    exact tendsto_const_nhds.sub (euler_tendsto_sol H.lip (by have := H.L2pos; nlinarith [H.hαL, H.hα])
      hX ω hω H.hh n)
  have hF := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
    (fun k => ((hEm 0).sub (hEm k)).aestronglyMeasurable) _ hlim
  have hE0 : ∀ ω, E 0 ω = eulerChain b σ h x₀ W n ω := fun ω => by simp [hE]
  simp only [hE0] at hF
  refine hF.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k => (htele k).trans ?_))
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have h2c : 0 ≤ 2 * h * c := by have := H.hh; positivity
  have := mul_le_mul_of_nonneg_left (by linarith : 1 - (1 / 2 : ℝ) ^ k ≤ 1) h2c
  have e : 2 * (h * c) = 2 * h * c * 1 := by ring
  rw [e]; exact this

end strong

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz

section pilink
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {L α σ : ℝ}

/-- A jointly measurable version of the solution map at the grid time `n h₀`: the limit of the
dyadic Euler schemes. -/
noncomputable def solLim (b : SDEState d → SDEState d) (σ : ℝ) (W : ℝ≥0 → Ω → SDEState d)
    (h₀ : ℝ) (n : ℕ) (p : SDEState d × Ω) : SDEState d :=
  limUnder atTop (fun k : ℕ => eulerChain b σ (h₀ / 2 ^ k) p.1 W (2 ^ k * n) p.2)

theorem measurable_solLim {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (hbm : Measurable b) (h₀ : ℝ) (n : ℕ) :
    Measurable (solLim b σ W h₀ n) := by
  have hk : ∀ k : ℕ, StronglyMeasurable
      (fun p : SDEState d × Ω => eulerChain b σ (h₀ / 2 ^ k) p.1 W (2 ^ k * n) p.2) := fun k => by
    have e : (fun p : SDEState d × Ω => eulerChain b σ (h₀ / 2 ^ k) p.1 W (2 ^ k * n) p.2)
        = fun p => eulerSeq b σ (h₀ / 2 ^ k) p.1 (incr W (h₀ / 2 ^ k) p.2) (2 ^ k * n) :=
      funext fun p => eulerChain_eq_incr _ _ _ _
    rw [e]
    exact ((measurable_eulerSeq b σ _ hbm _).comp
      (measurable_fst.prodMk ((measurable_incr hW _).comp measurable_snd))).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) hk).measurable

theorem solLim_eq (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {W : ℝ≥0 → Ω → SDEState d} {x : SDEState d} {X : ℝ≥0 → Ω → SDEState d}
    (hX : IsAddSolution b σ W x X) (ω : Ω) (hW0 : W 0 ω = 0) {h₀ : ℝ} (hh₀ : 0 < h₀) (n : ℕ) :
    solLim b σ W h₀ n (x, ω) = X ((n : ℝ) * h₀).toNNReal ω :=
  (euler_tendsto_sol hLip hL hX ω hW0 hh₀ n).limUnder_eq

/-- Invariance in integral form: `π(g) = ∫ E[g(X^x_t)] π(dx)` at grid times `t = n h₀`. -/
theorem integral_inv {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {Xs : SDEState d → ℝ≥0 → Ω → SDEState d} (hXs : ∀ x, IsAddSolution b σ W x (Xs x))
    {π : Measure (SDEState d)} [IsProbabilityMeasure π] (hinv : IsInvDiffusion P Xs π)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (n : ℕ) {g : SDEState d → ℝ} (hg : Measurable g)
    (hgi : Integrable g π) :
    Integrable (fun p : SDEState d × Ω => g (solLim b σ W h₀ n p)) (π.prod P) ∧
    ∫ x, g x ∂π = ∫ x, ∫ ω, g (Xs x ((n : ℝ) * h₀).toNNReal ω) ∂P ∂π := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  set Y := solLim b σ W h₀ n with hYdef
  have hY : Measurable Y := measurable_solLim hW hbm h₀ n
  set t := ((n : ℝ) * h₀).toNNReal with ht
  have hYeq : ∀ x, ∀ᵐ ω ∂P, Y (x, ω) = Xs x t ω := fun x => by
    filter_upwards [W0_ae hW] with ω hω
    exact solLim_eq hLip hL (hXs x) ω hω hh₀ n
  have hlaw : (π.prod P).map Y = π := by
    ext A hA
    rw [Measure.map_apply hY hA, Measure.prod_apply (hY hA), ← hinv t A hA]
    refine lintegral_congr fun x => measure_congr ?_
    filter_upwards [hYeq x] with ω hω
    change (Y (x, ω) ∈ A) = (Xs x t ω ∈ A)
    rw [hω]
  have hgi' : Integrable g ((π.prod P).map Y) := by rw [hlaw]; exact hgi
  have hint : Integrable (fun p => g (Y p)) (π.prod P) :=
    (integrable_map_measure hg.aestronglyMeasurable hY.aemeasurable).1 hgi'
  refine ⟨hint, ?_⟩
  calc ∫ x, g x ∂π = ∫ x, g x ∂((π.prod P).map Y) := by rw [hlaw]
    _ = ∫ p, g (Y p) ∂(π.prod P) := integral_map hY.aemeasurable hg.aestronglyMeasurable
    _ = ∫ x, ∫ ω, g (Y (x, ω)) ∂P ∂π := integral_prod _ hint
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact integral_congr_ae (by filter_upwards [hYeq x] with ω hω; rw [hω])

theorem integral_sq_le_of_eLpNorm {P : Measure Ω} {f : Ω → SDEState d}
    (hf : AEStronglyMeasurable f P) {r : ℝ} (hr : 0 ≤ r) (h : eLpNorm f 2 P ≤ ENNReal.ofReal r) :
    Integrable (fun ω => ‖f ω‖ ^ 2) P ∧ ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ r ^ 2 := by
  have hl : ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂P ≤ ENNReal.ofReal (r ^ 2) := by
    have e : ∀ ω, ENNReal.ofReal (‖f ω‖ ^ 2) = ‖f ω‖ₑ ^ (2 : ℝ) := fun ω => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
    simp_rw [e]
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num)]
    have e2 : eLpNorm' f 2 P = eLpNorm f 2 P := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]; norm_num
    rw [e2]
    calc eLpNorm f 2 P ^ (2 : ℝ) ≤ ENNReal.ofReal r ^ (2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
      _ = ENNReal.ofReal (r ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hr (by norm_num)]; norm_cast
  exact integrable_and_le_of_lintegral (hf.norm.pow 2) (fun _ => sq_nonneg _) (sq_nonneg r) hl

/-- Moment of the diffusion at grid times: `‖X^{x₀}_{jh} − x₀‖₂ ≤ 2hλ√(5Υ) + √(5Υ)`. -/
theorem sol_moment {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {h : ℝ} (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d)
    {X : ℝ≥0 → Ω → SDEState d} (hX : IsAddSolution b σ W x₀ X) (j : ℕ) :
    AEStronglyMeasurable (X ((j : ℝ) * h).toNNReal) P ∧
    eLpNorm (fun ω => X ((j : ℝ) * h).toNNReal ω - x₀) 2 P
      ≤ ENNReal.ofReal (2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))
        + Real.sqrt (5 * Upsilon2Sq b σ α L x₀)) := by
  have hbm := H.hbm
  have hL : 0 ≤ L := by have := H.L2pos; nlinarith [H.hαL, H.hα]
  have hEm := measurable_eulerChain (σ := σ) (h := h) hW hbm x₀ j
  have hXm : AEStronglyMeasurable (X ((j : ℝ) * h).toNNReal) P := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun k : ℕ => eulerChain b σ (h / 2 ^ k) x₀ W (2 ^ k * j))
      (fun k => (measurable_eulerChain hW hbm x₀ _).aestronglyMeasurable) ?_
    filter_upwards [W0_ae hW] with ω hω
    exact euler_tendsto_sol H.lip hL hX ω hω H.hh j
  refine ⟨hXm, ?_⟩
  have hU : 0 ≤ 5 * Upsilon2Sq b σ α L x₀ := by
    have := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1; linarith
  have e : (fun ω => X ((j : ℝ) * h).toNNReal ω - x₀)
      = (fun ω => -(eulerChain b σ h x₀ W j ω - X ((j : ℝ) * h).toNNReal ω))
        + (fun ω => eulerChain b σ h x₀ W j ω - x₀) := by funext ω; simp
  rw [e]
  refine (eLpNorm_add_le (hEm.aestronglyMeasurable.sub hXm).neg
    (hEm.sub_const _).aestronglyMeasurable (by norm_num)).trans ?_
  rw [ENNReal.ofReal_add (by have := H.hh; have := H.hα; positivity) (Real.sqrt_nonneg _)]
  refine add_le_add ?_ ?_
  · rw [eLpNorm_neg]; exact strong_err hW H hσ x₀ hX j
  · obtain ⟨i, bnd⟩ := eulerSeq_sq_moment (σ := σ) H.lip H.conv H.hα H.hαL H.hh H.hhα x₀ x₀ j
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] at bnd
    have bnd' := bnd.trans (M0_le_upsilon b hσ H.hα H.hαL x₀)
    have hm : AEStronglyMeasurable (fun z => ‖eulerSeq b σ h x₀ z j - x₀‖ ^ 2) (noiseLaw d h) :=
      (((measurable_eulerSeq_z b σ h hbm x₀ j).sub_const x₀).norm.pow_const 2).aestronglyMeasurable
    have e2 : ∀ ω, ‖eulerChain b σ h x₀ W j ω - x₀‖ ^ 2
        = (fun z => ‖eulerSeq b σ h x₀ z j - x₀‖ ^ 2) (incr W h ω) := fun ω => by
      simp only; rw [eulerChain_eq_incr]
    refine eLpNorm_two_le_of_integral ?_ ?_
    · simp_rw [e2]; exact integrable_incr hW H.hh _ hm i
    · simp_rw [e2]; rw [integral_incr hW H.hh _ hm]; exact bnd'

theorem integral_norm_sol_le {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {h : ℝ} (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d)
    {X : ℝ≥0 → Ω → SDEState d} (hX : IsAddSolution b σ W x₀ X) (j : ℕ) :
    Integrable (fun ω => ‖X ((j : ℝ) * h).toNNReal ω - x₀‖) P ∧
    ∫ ω, ‖X ((j : ℝ) * h).toNNReal ω - x₀‖ ∂P
      ≤ 2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))
        + Real.sqrt (5 * Upsilon2Sq b σ α L x₀) := by
  obtain ⟨hm, hb⟩ := sol_moment hW H hσ x₀ hX j
  have hr : 0 ≤ 2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))
      + Real.sqrt (5 * Upsilon2Sq b σ α L x₀) := by have := H.hh; have := H.hα; positivity
  obtain ⟨i2, b2⟩ := integral_sq_le_of_eLpNorm (hm.sub aestronglyMeasurable_const) hr hb
  have hmn : AEStronglyMeasurable (fun ω => ‖X ((j : ℝ) * h).toNNReal ω - x₀‖) P := (hm.sub aestronglyMeasurable_const).norm
  refine ⟨integrable_of_sq hmn i2, ?_⟩
  have := integral_norm_le_sqrt hmn i2
  simp only [abs_norm] at this
  exact this.trans ((Real.sqrt_le_sqrt b2).trans (Real.sqrt_sq hr).le)

/-- `π` has a finite first moment: `∫|x − x₀| π(dx) ≤ 2hλ√(5Υ) + √(5Υ)`. -/
theorem pi_moment {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {h : ℝ} (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d)
    {Xs : SDEState d → ℝ≥0 → Ω → SDEState d} (hXs : ∀ x, IsAddSolution b σ W x (Xs x))
    {π : Measure (SDEState d)} [IsProbabilityMeasure π] (hinv : IsInvDiffusion P Xs π) :
    Integrable (fun x => ‖x - x₀‖) π ∧
    ∫ x, ‖x - x₀‖ ∂π ≤ 2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))
        + Real.sqrt (5 * Upsilon2Sq b σ α L x₀) := by
  set m := 2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))
        + Real.sqrt (5 * Upsilon2Sq b σ α L x₀) with hm
  have hm0 : 0 ≤ m := by have := H.hh; have := H.hα; positivity
  have hL : 0 ≤ L := by have := H.L2pos; nlinarith [H.hαL, H.hα]
  have hα := H.hα
  -- truncated moments
  have key : ∀ M : ℕ, ∫ x, min ‖x - x₀‖ (M : ℝ) ∂π ≤ m := by
    intro M
    have hgm : Measurable (fun x : SDEState d => min ‖x - x₀‖ (M : ℝ)) := by fun_prop
    have hgi : Integrable (fun x : SDEState d => min ‖x - x₀‖ (M : ℝ)) π := by
      refine (integrable_const (M : ℝ)).mono' hgm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_right _ _
    set F : ℕ → SDEState d → ℝ := fun j x =>
      min (Real.exp (-α * ((j : ℝ) * h)) * ‖x - x₀‖) (M : ℝ) with hF
    have hstep : ∀ j : ℕ, ∫ x, min ‖x - x₀‖ (M : ℝ) ∂π ≤ ∫ x, F j x ∂π + m := by
      intro j
      set t := ((j : ℝ) * h).toNNReal with ht
      have htc : ((t : ℝ≥0) : ℝ) = (j : ℝ) * h := Real.coe_toNNReal _ (by have := H.hh; positivity)
      obtain ⟨-, e⟩ := integral_inv hW H.lip hL hXs hinv H.hh j hgm hgi
      rw [e]
      obtain ⟨iX, bX⟩ := integral_norm_sol_le hW H hσ x₀ (hXs x₀) j
      have hFi : Integrable (fun x => F j x) π := by
        refine (integrable_const (M : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (Nat.cast_nonneg _))]
        exact min_le_right _ _
      have hin : ∀ x, ∫ ω, min ‖Xs x t ω - x₀‖ (M : ℝ) ∂P ≤ F j x + m := by
        intro x
        have hpt : ∀ ω, min ‖Xs x t ω - x₀‖ (M : ℝ) ≤ F j x + ‖Xs x₀ t ω - x₀‖ := fun ω => by
          have hc := sol_contract H.lip H.conv (hXs x) (hXs x₀) ω t
          rw [htc] at hc
          have htri : ‖Xs x t ω - x₀‖ ≤ ‖Xs x t ω - Xs x₀ t ω‖ + ‖Xs x₀ t ω - x₀‖ := by
            have := norm_add_le (Xs x t ω - Xs x₀ t ω) (Xs x₀ t ω - x₀)
            rwa [sub_add_sub_cancel] at this
          simp only [hF]
          have h0 : 0 ≤ ‖Xs x₀ t ω - x₀‖ := norm_nonneg _
          rcases le_total (Real.exp (-α * ((j : ℝ) * h)) * ‖x - x₀‖) (M : ℝ) with hle | hle
          · rw [min_eq_left hle]; exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right hle]; exact (min_le_right _ _).trans (by linarith)
        calc ∫ ω, min ‖Xs x t ω - x₀‖ (M : ℝ) ∂P ≤ ∫ ω, (F j x + ‖Xs x₀ t ω - x₀‖) ∂P :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
                le_min (norm_nonneg _) (Nat.cast_nonneg _)) ((integrable_const _).add iX)
                (Filter.Eventually.of_forall hpt)
          _ = F j x + ∫ ω, ‖Xs x₀ t ω - x₀‖ ∂P := by
              rw [integral_add (integrable_const _) iX, integral_const]; simp; rfl
          _ ≤ F j x + m := by linarith
      calc ∫ x, ∫ ω, min ‖Xs x t ω - x₀‖ (M : ℝ) ∂P ∂π ≤ ∫ x, (F j x + m) ∂π :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => integral_nonneg fun ω =>
              le_min (norm_nonneg _) (Nat.cast_nonneg _)) (hFi.add (integrable_const _))
              (Filter.Eventually.of_forall hin)
        _ = ∫ x, F j x ∂π + m := by rw [integral_add hFi (integrable_const _), integral_const]; simp
    have hexp : Tendsto (fun j : ℕ => Real.exp (-α * ((j : ℝ) * h))) atTop (𝓝 0) := by
      have : Tendsto (fun j : ℕ => -α * ((j : ℝ) * h)) atTop atBot := by
        have h1 : Tendsto (fun j : ℕ => (j : ℝ) * h) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const H.hh
        exact h1.const_mul_atTop_of_neg (by linarith)
      exact Real.tendsto_exp_atBot.comp this
    have hdct : Tendsto (fun j => ∫ x, F j x ∂π) atTop (𝓝 (∫ _x, (0 : ℝ) ∂π)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ)) (fun j => by
        simp only [hF]; exact (by fun_prop : Measurable (fun x => min (Real.exp (-α * ((j : ℝ) * h)) * ‖x - x₀‖) (M : ℝ))).aestronglyMeasurable)
        (integrable_const _) (fun j => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => ?_)
      · simp only [hF]
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (Nat.cast_nonneg _))]
        exact min_le_right _ _
      · have h2 : Tendsto (fun j : ℕ => min (Real.exp (-α * ((j : ℝ) * h)) * ‖x - x₀‖) (M : ℝ))
            atTop (𝓝 (min (0 * ‖x - x₀‖) (M : ℝ))) :=
          (hexp.mul_const ‖x - x₀‖).min tendsto_const_nhds
        rw [zero_mul, min_eq_left (Nat.cast_nonneg M)] at h2
        exact h2
    simp only [integral_zero] at hdct
    exact ge_of_tendsto' (by simpa using hdct.add_const m) hstep
  -- monotone limit in M
  have hl : ∫⁻ x, ENNReal.ofReal ‖x - x₀‖ ∂π ≤ ENNReal.ofReal m := by
    have hpt : ∀ x, ENNReal.ofReal ‖x - x₀‖
        = liminf (fun M : ℕ => ENNReal.ofReal (min ‖x - x₀‖ (M : ℝ))) atTop := fun x => by
      refine (Tendsto.liminf_eq ?_).symm
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖x - x₀‖⌉₊) fun M hM => ?_
      rw [min_eq_left]; exact (Nat.le_ceil _).trans (by exact_mod_cast hM)
    simp_rw [hpt]
    refine (lintegral_liminf_le' (u := atTop)
      (f := fun (M : ℕ) (x : SDEState d) => ENNReal.ofReal (min ‖x - x₀‖ (M : ℝ))) fun M => (by fun_prop : Measurable
      (fun x : SDEState d => ENNReal.ofReal (min ‖x - x₀‖ (M : ℝ)))).aemeasurable).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun M => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_le_ofReal (key M)
    · refine (integrable_const (M : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_right _ _
    · exact Filter.Eventually.of_forall fun x => le_min (norm_nonneg _) (Nat.cast_nonneg _)
  exact integrable_and_le_of_lintegral (by fun_prop) (fun _ => norm_nonneg _) hm0 hl

/-- Convergence of the diffusion to `π` at grid times:
`|E f(X^{x₀}_t) − π(f)| ≤ K e^{−α t} (2hλ√(5Υ) + √(5Υ))`, `t = j h`. -/
theorem sol_to_pi {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {h : ℝ} (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d)
    {Xs : SDEState d → ℝ≥0 → Ω → SDEState d} (hXs : ∀ x, IsAddSolution b σ W x (Xs x))
    {π : Measure (SDEState d)} [IsProbabilityMeasure π] (hinv : IsInvDiffusion P Xs π)
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hfi : Integrable f π) (j : ℕ) :
    |∫ ω, f (Xs x₀ ((j : ℝ) * h).toNNReal ω) ∂P - ∫ x, f x ∂π|
      ≤ K * Real.exp (-α * ((j : ℝ) * h)) * (2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))
        + Real.sqrt (5 * Upsilon2Sq b σ α L x₀)) := by
  set m := 2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))
        + Real.sqrt (5 * Upsilon2Sq b σ α L x₀) with hm
  have hL : 0 ≤ L := by have := H.L2pos; nlinarith [H.hαL, H.hα]
  have hbm := H.hbm
  set t := ((j : ℝ) * h).toNNReal with ht
  have htc : ((t : ℝ≥0) : ℝ) = (j : ℝ) * h := Real.coe_toNNReal _ (by have := H.hh; positivity)
  obtain ⟨hint, e⟩ := integral_inv hW H.lip hL hXs hinv H.hh j hf.continuous.measurable hfi
  obtain ⟨iπ, bπ⟩ := pi_moment hW H hσ x₀ hXs hinv
  obtain ⟨iX, -⟩ := integral_norm_sol_le hW H hσ x₀ (hXs x₀) j
  set G : SDEState d → ℝ := fun x => ∫ ω, f (Xs x t ω) ∂P with hG
  have hexp1 : Real.exp (-α * ((j : ℝ) * h)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := H.hα; have := H.hh; have : (0:ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_nonneg this H.hh.le]
  have hfx₀ : Integrable (fun ω => f (Xs x₀ t ω)) P := by
    refine ((integrable_const (|f x₀|)).add (iX.const_mul (K : ℝ))).mono'
      (hf.continuous.comp_aestronglyMeasurable (sol_moment hW H hσ x₀ (hXs x₀) j).1)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have := lip_abs_le hf (Xs x₀ t ω) x₀
    have := abs_sub_abs_le_abs_sub (f (Xs x₀ t ω)) (f x₀)
    simp only [Pi.add_apply]; linarith
  have hfx : ∀ x, Integrable (fun ω => f (Xs x t ω)) P := fun x => by
    refine ((integrable_const (K * ‖x - x₀‖)).add hfx₀.abs).mono'
      (hf.continuous.comp_aestronglyMeasurable (sol_moment hW H hσ x (hXs x) j).1)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hc := sol_contract H.lip H.conv (hXs x) (hXs x₀) ω t
    rw [htc] at hc
    have h1 := lip_abs_le hf (Xs x t ω) (Xs x₀ t ω)
    have h2 := abs_sub_abs_le_abs_sub (f (Xs x t ω)) (f (Xs x₀ t ω))
    have h3 : (K : ℝ) * ‖Xs x t ω - Xs x₀ t ω‖ ≤ K * ‖x - x₀‖ :=
      mul_le_mul_of_nonneg_left (hc.trans (by nlinarith [norm_nonneg (x - x₀)])) K.2
    simp only [Pi.add_apply]; linarith
  have hGdiff : ∀ x, |G x₀ - G x| ≤ K * Real.exp (-α * ((j : ℝ) * h)) * ‖x - x₀‖ := fun x => by
    refine abs_integral_sub_le_const (hfx x₀) (hfx x) fun ω => ?_
    refine (lip_abs_le hf _ _).trans ?_
    have hc := sol_contract H.lip H.conv (hXs x₀) (hXs x) ω t
    rw [htc, norm_sub_rev x₀ x] at hc
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc K.2
  -- integrability of G
  have hYeq : ∀ x, ∫ ω, f (solLim b σ W h j (x, ω)) ∂P = G x := fun x => by
    refine integral_congr_ae ?_
    filter_upwards [W0_ae hW] with ω hω
    rw [solLim_eq H.lip hL (hXs x) ω hω H.hh j]
  have hGi : Integrable G π := by
    have := hint.integral_prod_left
    simp only [hYeq] at this
    exact this
  rw [e]
  change |G x₀ - ∫ x, G x ∂π| ≤ _
  have e2 : G x₀ - ∫ x, G x ∂π = ∫ x, (G x₀ - G x) ∂π := by
    rw [integral_sub (integrable_const _) hGi, integral_const]; simp
  rw [e2]
  calc |∫ x, (G x₀ - G x) ∂π| ≤ ∫ x, |G x₀ - G x| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ x, (K : ℝ) * Real.exp (-α * ((j : ℝ) * h)) * ‖x - x₀‖ ∂π :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (iπ.const_mul _) (Filter.Eventually.of_forall hGdiff)
    _ = (K : ℝ) * Real.exp (-α * ((j : ℝ) * h)) * ∫ x, ‖x - x₀‖ ∂π := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left bπ (by positivity)

end pilink

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz

section bias
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
  {f : SDEState d → ℝ} {K : ℝ≥0}

/-- `m_h(n) = E f(X̄^{h,x₀}_n)` on the canonical space. -/
noncomputable def meanH (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (n : ℕ) : ℝ :=
  ∫ z, f (eulerSeq b σ h x₀ z n) ∂noiseLaw d h

/-- `ℓ_h = lim_n m_h(n)`. -/
noncomputable def ellH (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) : ℝ :=
  limUnder atTop (meanH b σ h f x₀)

theorem sqrt_pow_le_exp (H : LHyp b L α h) (k : ℕ) :
    Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k ≤ Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
  have h1 := sqrt_le_exp_half (-2 * α * h + h ^ 2 * L ^ 2)
  rw [show 1 + (-2 * α * h + h ^ 2 * L ^ 2) = 1 - 2 * α * h + h ^ 2 * L ^ 2 by ring] at h1
  calc Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
      ≤ Real.exp ((-2 * α * h + h ^ 2 * L ^ 2) / 2) ^ k :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 k
    _ = Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

theorem ellH_spec (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d) :
    Tendsto (meanH b σ h f x₀) atTop (𝓝 (ellH b σ h f x₀)) ∧
    ∀ k : ℕ, |meanH b σ h f x₀ k - ellH b σ h f x₀|
      ≤ K * Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀) := by
  obtain ⟨ℓ, hℓ⟩ := ell_exists (σ := σ) H.lip H.conv H.hα H.hαL H.hh H.hhα hf x₀
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) with hq
  have hL2 := H.L2pos
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    have := H.hhα
    rw [le_div_iff₀ (by positivity)] at this
    have h1 := mul_le_mul_of_nonneg_left this H.hh.le
    have h2 := mul_pos H.hα H.hh
    nlinarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have ht : Tendsto (meanH b σ h f x₀) atTop (𝓝 ℓ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (K : ℝ)).mul_const
      (Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α))
    rw [mul_zero, zero_mul] at h0
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h0
    rw [Real.norm_eq_abs]; exact hℓ k
  have hlim : ellH b σ h f x₀ = ℓ := ht.limUnder_eq
  rw [hlim]
  refine ⟨ht, fun k => (hℓ k).trans ?_⟩
  have hM := M0_le_upsilon b hσ H.hα H.hαL x₀
  refine mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_pow_le_exp H k) K.2)
    (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _) (by positivity)

theorem meanH_eq_omega {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (n : ℕ) :
    meanH b σ h f x₀ n = ∫ ω, f (eulerChain b σ h x₀ W n ω) ∂P := by
  simp_rw [eulerChain_eq_incr]
  rw [integral_incr hW H.hh (fun z => f (eulerSeq b σ h x₀ z n))
    (hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h H.hbm x₀ n)).aestronglyMeasurable]
  rfl

theorem integrable_f_euler_omega {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (n : ℕ) : Integrable (fun ω => f (eulerChain b σ h x₀ W n ω)) P := by
  simp_rw [eulerChain_eq_incr]
  exact integrable_incr hW H.hh (fun z => f (eulerSeq b σ h x₀ z n))
    (hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h H.hbm x₀ n)).aestronglyMeasurable
    (integrable_lip_eulerSeq H.lip H.conv H.hα H.hαL H.hh H.hhα hf x₀ n)

/-- Bias of the Euler limit against the invariant law: `|ℓ_h − π(f)| ≤ 2 K h λ √(5Υ)`. -/
theorem ellH_sub_pi {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d)
    {Xs : SDEState d → ℝ≥0 → Ω → SDEState d} (hXs : ∀ x, IsAddSolution b σ W x (Xs x))
    {π : Measure (SDEState d)} [IsProbabilityMeasure π] (hinv : IsInvDiffusion P Xs π)
    (hf : LipschitzWith K f) (hfi : Integrable f π) :
    |ellH b σ h f x₀ - ∫ x, f x ∂π|
      ≤ K * (2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))) := by
  set c2 := 2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀))) with hc2
  set m := c2 + Real.sqrt (5 * Upsilon2Sq b σ α L x₀) with hm
  have hc20 : 0 ≤ c2 := by have := H.hh; have := H.hα; positivity
  have hbnd : ∀ j : ℕ, |meanH b σ h f x₀ j - ∫ x, f x ∂π|
      ≤ K * c2 + K * Real.exp (-α * ((j : ℝ) * h)) * m := by
    intro j
    set t := ((j : ℝ) * h).toNNReal with ht
    have hpi := sol_to_pi hW H hσ x₀ hXs hinv hf hfi j
    obtain ⟨hXm, hXb⟩ := sol_moment hW H hσ x₀ (hXs x₀) j
    have hEm := measurable_eulerChain (σ := σ) (h := h) hW H.hbm x₀ j
    obtain ⟨i2, b2⟩ := integral_sq_le_of_eLpNorm (hEm.aestronglyMeasurable.sub hXm) hc20
      (strong_err hW H hσ x₀ (hXs x₀) j)
    have hn := integral_norm_le_sqrt (hEm.aestronglyMeasurable.sub hXm).norm (by simpa using i2)
    simp only [abs_norm] at hn
    have hn' : ∫ ω, ‖eulerChain b σ h x₀ W j ω - Xs x₀ t ω‖ ∂P ≤ c2 :=
      hn.trans ((Real.sqrt_le_sqrt b2).trans (Real.sqrt_sq hc20).le)
    have hfE := integrable_f_euler_omega (σ := σ) hW H hf x₀ j
    obtain ⟨iX, -⟩ := integral_norm_sol_le hW H hσ x₀ (hXs x₀) j
    have hfX : Integrable (fun ω => f (Xs x₀ t ω)) P := by
      refine ((integrable_const (|f x₀|)).add (iX.const_mul (K : ℝ))).mono'
        (hf.continuous.comp_aestronglyMeasurable hXm) (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      have := lip_abs_le hf (Xs x₀ t ω) x₀
      have := abs_sub_abs_le_abs_sub (f (Xs x₀ t ω)) (f x₀)
      simp only [Pi.add_apply]; linarith
    have hEX : |∫ ω, f (eulerChain b σ h x₀ W j ω) ∂P - ∫ ω, f (Xs x₀ t ω) ∂P| ≤ K * c2 := by
      refine (abs_integral_sub_le_integral hfE hfX).trans ?_
      have hiK : Integrable (fun ω => (K : ℝ) * ‖eulerChain b σ h x₀ W j ω - Xs x₀ t ω‖) P :=
        (integrable_of_sq (hEm.aestronglyMeasurable.sub hXm).norm (by simpa using i2)).const_mul _
      calc ∫ ω, |f (eulerChain b σ h x₀ W j ω) - f (Xs x₀ t ω)| ∂P
          ≤ ∫ ω, (K : ℝ) * ‖eulerChain b σ h x₀ W j ω - Xs x₀ t ω‖ ∂P :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hiK
              (Filter.Eventually.of_forall fun ω => lip_abs_le hf _ _)
        _ = K * ∫ ω, ‖eulerChain b σ h x₀ W j ω - Xs x₀ t ω‖ ∂P := integral_const_mul _ _
        _ ≤ K * c2 := mul_le_mul_of_nonneg_left hn' K.2
    rw [meanH_eq_omega hW H hf x₀ j]
    calc _ = |(∫ ω, f (eulerChain b σ h x₀ W j ω) ∂P - ∫ ω, f (Xs x₀ t ω) ∂P)
          + (∫ ω, f (Xs x₀ t ω) ∂P - ∫ x, f x ∂π)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hEX hpi)
  obtain ⟨ht, -⟩ := ellH_spec H hσ hf x₀
  have hexp : Tendsto (fun j : ℕ => Real.exp (-α * ((j : ℝ) * h))) atTop (𝓝 0) := by
    have : Tendsto (fun j : ℕ => -α * ((j : ℝ) * h)) atTop atBot := by
      have h1 : Tendsto (fun j : ℕ => (j : ℝ) * h) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const H.hh
      exact h1.const_mul_atTop_of_neg (by linarith [H.hα])
    exact Real.tendsto_exp_atBot.comp this
  have hR : Tendsto (fun j : ℕ => (K : ℝ) * c2 + K * Real.exp (-α * ((j : ℝ) * h)) * m) atTop
      (𝓝 (K * c2 + K * 0 * m)) :=
    tendsto_const_nhds.add ((hexp.const_mul _).mul_const _)
  simp only [mul_zero, zero_mul, add_zero] at hR
  exact le_of_tendsto_of_tendsto' ((ht.sub_const _).abs) hR hbnd

end bias

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz

section omega
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
  {f : SDEState d → ℝ} {K : ℝ≥0}

theorem eLpNorm_two_le_of_integral' {E : Type*} [NormedAddCommGroup E] {μ : Measure Ω}
    {g : Ω → E} (hi : Integrable (fun ω => ‖g ω‖ ^ 2) μ) {M : ℝ}
    (hM : ∫ ω, ‖g ω‖ ^ 2 ∂μ ≤ M) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  have hM0 : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans hM
  have hl : ∫⁻ ω, ENNReal.ofReal (‖g ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hM
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have e : ∀ x, ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖g x‖ ^ 2) := fun x => by
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num)]
    norm_cast
  simp_rw [e]
  calc (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal)
      ≤ (ENNReal.ofReal M) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.rpow_le_rpow hl (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt M) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM0 (by norm_num), Real.sqrt_eq_rpow]
        norm_num

/-- Transfer of an `L²` norm from the canonical space. -/
theorem eLpNorm_incr {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {γ : ℝ} (hγ : 0 < γ) (Φ : (ℕ → SDEState d) → ℝ)
    (hΦ : Measurable Φ) (c : ℝ) :
    eLpNorm (fun ω => Φ (incr W γ ω) - c) 2 P = eLpNorm (fun z => Φ z - c) 2 (noiseLaw d γ) := by
  have := eLpNorm_map_measure (p := 2) (μ := P) (g := fun z => Φ z - c)
    ((hΦ.sub_const c).aestronglyMeasurable) (measurable_incr hW γ).aemeasurable
  rw [map_incr hW hγ] at this
  rw [this]; rfl

theorem measurable_levAvg (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d) (τ T : ℝ) :
    Measurable (levAvg b σ f x₀ h τ T) := by
  unfold levAvg
  refine Measurable.const_mul (Finset.measurable_sum _ fun n _ => Measurable.const_mul ?_ _) _
  exact (hf.continuous.measurable.comp (measurable_fine H x₀ (2 * n))).sub
    (hf.continuous.measurable.comp (measurable_coarse H x₀ n))

theorem measurable_lev0Avg (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d) (τ T : ℝ) :
    Measurable (lev0Avg b σ f x₀ h τ T) := by
  unfold lev0Avg
  refine Measurable.const_mul (Finset.measurable_sum _ fun n _ => Measurable.const_mul ?_ _) _
  exact hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h H.hbm x₀ n)

theorem levD_incr (x₀ : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (n : ℕ) (ω : Ω) :
    levD b σ h f x₀ n (incr W (h / 2) ω)
      = f (eulerChain b σ (h / 2) x₀ W (2 * n) ω) - f (eulerChain b σ h x₀ W n ω) := by
  unfold levD
  rw [eulerChain_eq_incr, eulerChain_eq_incr, incr_eq_pairN W h ω]

/-- Expectation of a level average on `Ω`. -/
theorem integral_levAvg_incr {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (τ T : ℝ) :
    ∫ ω, levAvg b σ f x₀ h τ T (incr W (h / 2) ω) ∂P
      = (T - τ)⁻¹ * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1),
          stepW h τ T n * (meanH b σ (h / 2) f x₀ (2 * n) - meanH b σ h f x₀ n) := by
  unfold levAvg
  simp_rw [levD_incr]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_sub (integrable_f_euler_omega hW H.half hf x₀ _)
      (integrable_f_euler_omega hW H hf x₀ _), ← meanH_eq_omega hW H.half hf x₀,
      ← meanH_eq_omega hW H hf x₀]
  · intro n _
    exact ((integrable_f_euler_omega hW H.half hf x₀ _).sub
      (integrable_f_euler_omega hW H hf x₀ _)).const_mul _

theorem integral_lev0Avg_incr {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (τ T : ℝ) :
    ∫ ω, lev0Avg b σ f x₀ h τ T (incr W h ω) ∂P
      = (T - τ)⁻¹ * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * meanH b σ h f x₀ n := by
  unfold lev0Avg
  simp_rw [← eulerChain_eq_incr]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, ← meanH_eq_omega hW H hf x₀]
  · intro n _
    exact (integrable_f_euler_omega hW H hf x₀ _).const_mul _

/-- `L²` deviation of a level average on `Ω` (levels with `T − τ` not too small). -/
theorem eLpNorm_levAvg {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    eLpNorm (fun ω => levAvg b σ f x₀ h τ T (incr W (h / 2) ω)
        - ∫ ω', levAvg b σ f x₀ h τ T (incr W (h / 2) ω') ∂P) 2 P
      ≤ ENNReal.ofReal (Real.sqrt (46 * h * (K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * Upsilon2Sq b σ α L x₀
          * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / (α * (T - τ)))) := by
  have hh2 : 0 < h / 2 := by linarith [H.hh]
  have hm := measurable_levAvg (σ := σ) H hf x₀ τ T
  have e : ∫ ω', levAvg b σ f x₀ h τ T (incr W (h / 2) ω') ∂P
      = ∫ z, levAvg b σ f x₀ h τ T z ∂noiseLaw d (h / 2) :=
    integral_incr hW hh2 _ hm.aestronglyMeasurable
  rw [e, eLpNorm_incr hW hh2 _ hm]
  obtain ⟨i2, -⟩ := sq_levAvg (σ := σ) H hσ hf x₀ hτ hτT
  have hi : Integrable (fun z => levAvg b σ f x₀ h τ T z) (noiseLaw d (h / 2)) :=
    integrable_of_sq hm.aestronglyMeasurable i2
  refine eLpNorm_two_le_of_integral' ?_ ?_
  · simp only [Real.norm_eq_abs, sq_abs]
    have : ∀ z, (levAvg b σ f x₀ h τ T z - ∫ y, levAvg b σ f x₀ h τ T y ∂noiseLaw d (h / 2)) ^ 2
        = levAvg b σ f x₀ h τ T z ^ 2 - 2 * (∫ y, levAvg b σ f x₀ h τ T y ∂noiseLaw d (h / 2))
          * levAvg b σ f x₀ h τ T z + (∫ y, levAvg b σ f x₀ h τ T y ∂noiseLaw d (h / 2)) ^ 2 :=
      fun z => by ring
    simp_rw [this]
    exact (i2.sub (hi.const_mul _)).add (integrable_const _)
  · simp only [Real.norm_eq_abs, sq_abs]
    exact var_levAvg (σ := σ) H hσ hf x₀ hτ hτT

theorem eLpNorm_lev0Avg {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    eLpNorm (fun ω => lev0Avg b σ f x₀ h τ T (incr W h ω)
        - ∫ ω', lev0Avg b σ f x₀ h τ T (incr W h ω') ∂P) 2 P
      ≤ ENNReal.ofReal (Real.sqrt (20 * (K : ℝ) ^ 2 * Upsilon2Sq b σ α L x₀ / (α * (T - τ)))) := by
  have hm := measurable_lev0Avg (σ := σ) H hf x₀ τ T
  have e : ∫ ω', lev0Avg b σ f x₀ h τ T (incr W h ω') ∂P
      = ∫ z, lev0Avg b σ f x₀ h τ T z ∂noiseLaw d h :=
    integral_incr hW H.hh _ hm.aestronglyMeasurable
  rw [e, eLpNorm_incr hW H.hh _ hm]
  -- square integrability of the level-0 average
  set N := ⌊T / h⌋₊ + 1
  have hD2 : ∀ n, Integrable (fun z => f (eulerSeq b σ h x₀ z n) ^ 2) (noiseLaw d h) := fun n =>
    (lip_comp_sq hf (measurable_eulerSeq_z b σ h H.hbm x₀ n) x₀ (chain_moment0 (σ := σ) H hσ x₀ n).1).1
  have hD : ∀ n, Integrable (fun z => f (eulerSeq b σ h x₀ z n)) (noiseLaw d h) := fun n =>
    int_chain H hf x₀ n
  have i2 : Integrable (fun z => lev0Avg b σ f x₀ h τ T z ^ 2) (noiseLaw d h) := by
    have hS : ∀ z, ((T - τ)⁻¹ * ∑ n ∈ Finset.range N, stepW h τ T n * f (eulerSeq b σ h x₀ z n)) ^ 2
        = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, ((T - τ)⁻¹ ^ 2 * (stepW h τ T n * stepW h τ T m))
          * (f (eulerSeq b σ h x₀ z n) * f (eulerSeq b σ h x₀ z m)) := fun z => by
      rw [mul_pow, pow_two (∑ n ∈ Finset.range N, stepW h τ T n * f (eulerSeq b σ h x₀ z n)),
        Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
    have e2 : (fun z => lev0Avg b σ f x₀ h τ T z ^ 2) = fun z => ∑ n ∈ Finset.range N,
        ∑ m ∈ Finset.range N, ((T - τ)⁻¹ ^ 2 * (stepW h τ T n * stepW h τ T m))
          * (f (eulerSeq b σ h x₀ z n) * f (eulerSeq b σ h x₀ z m)) :=
      funext fun z => hS z
    rw [e2]
    exact integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ =>
      (integrable_mul_of_sq (hD n).aestronglyMeasurable (hD m).aestronglyMeasurable (hD2 n) (hD2 m)).const_mul _
  have hi : Integrable (fun z => lev0Avg b σ f x₀ h τ T z) (noiseLaw d h) :=
    integrable_of_sq hm.aestronglyMeasurable i2
  refine eLpNorm_two_le_of_integral' ?_ ?_
  · simp only [Real.norm_eq_abs, sq_abs]
    have : ∀ z, (lev0Avg b σ f x₀ h τ T z - ∫ y, lev0Avg b σ f x₀ h τ T y ∂noiseLaw d h) ^ 2
        = lev0Avg b σ f x₀ h τ T z ^ 2 - 2 * (∫ y, lev0Avg b σ f x₀ h τ T y ∂noiseLaw d h)
          * lev0Avg b σ f x₀ h τ T z + (∫ y, lev0Avg b σ f x₀ h τ T y ∂noiseLaw d h) ^ 2 :=
      fun z => by ring
    simp_rw [this]
    exact (i2.sub (hi.const_mul _)).add (integrable_const _)
  · simp only [Real.norm_eq_abs, sq_abs]
    exact var_lev0Avg (σ := σ) H hσ hf x₀ hτ hτT

/-- Crude `L²` bound of the finest level average on `Ω`. -/
theorem eLpNorm_levAvg_crude {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    eLpNorm (fun ω => levAvg b σ f x₀ h τ T (incr W (h / 2) ω) - 0) 2 P
      ≤ ENNReal.ofReal (Real.sqrt ((K : ℝ) ^ 2 * (h ^ 2 * (L ^ 2 / α) ^ 2)
          * (5 * Upsilon2Sq b σ α L x₀))) := by
  have hh2 : 0 < h / 2 := by linarith [H.hh]
  have hm := measurable_levAvg (σ := σ) H hf x₀ τ T
  rw [eLpNorm_incr hW hh2 _ hm]
  obtain ⟨i2, b2⟩ := sq_levAvg (σ := σ) H hσ hf x₀ hτ hτT
  refine eLpNorm_two_le_of_integral' ?_ ?_
  · simpa using i2
  · simpa using b2

end omega

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz

theorem avg_dev (w u e : ℕ → ℝ) (N : ℕ) {S : ℝ} (hS : 0 < S) (hw : ∀ n, 0 ≤ w n)
    (hsum : ∑ n ∈ Finset.range N, w n = S) (c : ℝ) (hu : ∀ n, |u n - c| ≤ e n) :
    |S⁻¹ * ∑ n ∈ Finset.range N, w n * u n - c| ≤ S⁻¹ * ∑ n ∈ Finset.range N, w n * e n := by
  have hc : c = S⁻¹ * ∑ n ∈ Finset.range N, w n * c := by
    rw [← Finset.sum_mul, hsum]; field_simp
  have : S⁻¹ * ∑ n ∈ Finset.range N, w n * u n - c
      = S⁻¹ * ∑ n ∈ Finset.range N, w n * (u n - c) := by
    conv_lhs => rw [hc]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ => by ring
  rw [this, abs_mul, abs_of_pos (inv_pos.mpr hS)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hS).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw n)]
  exact mul_le_mul_of_nonneg_left (hu n) (hw n)

section mean
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
  {f : SDEState d → ℝ} {K : ℝ≥0}

theorem LHyp.rate_pos (H : LHyp b L α h) : 0 < α - h * L ^ 2 / 2 := by
  have := H.hL2; have := H.hα; linarith

theorem mean_level_dev {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    |∫ ω, levAvg b σ f x₀ h τ T (incr W (h / 2) ω) ∂P
        - (ellH b σ (h / 2) f x₀ - ellH b σ h f x₀)|
      ≤ (T - τ)⁻¹ * (2 * K * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)
          * (Real.exp ((α - h * L ^ 2 / 2) * h) * Real.exp (-((α - h * L ^ 2 / 2) * τ))
            / (α - h * L ^ 2 / 2))) := by
  rw [integral_levAvg_incr hW H hf x₀ τ T]
  set a := α - h * L ^ 2 / 2 with ha
  have ha0 : 0 < a := H.rate_pos
  set c5 := Real.sqrt (5 * Upsilon2Sq b σ α L x₀)
  have hTτ : 0 < T - τ := by linarith
  have key := avg_dev (stepW h τ T)
    (fun n => meanH b σ (h / 2) f x₀ (2 * n) - meanH b σ h f x₀ n)
    (fun n => 2 * K * c5 * Real.exp (-(a * h) * n)) (⌊T / h⌋₊ + 1) hTτ
    (stepW_nonneg hτT.le) (sum_stepW H.hh hτT.le) (ellH b σ (h / 2) f x₀ - ellH b σ h f x₀)
    (fun n => by
      have e1 := (ellH_spec (σ := σ) H.half hσ hf x₀).2 (2 * n)
      have e2 := (ellH_spec (σ := σ) H hσ hf x₀).2 n
      have hexp : Real.exp (-((α - h / 2 * L ^ 2 / 2) * (h / 2)) * ((2 * n : ℕ) : ℝ))
          ≤ Real.exp (-(a * h) * n) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        have : 0 ≤ h * L ^ 2 * h * n := by have := H.hh; positivity
        have e : -((α - h / 2 * L ^ 2 / 2) * (h / 2)) * (2 * (n : ℝ)) - (-(a * h) * n)
            = -(h * L ^ 2 * h * n) / 4 := by rw [ha]; ring
        linarith
      have hK : (0 : ℝ) ≤ K := K.2
      have hc5 : 0 ≤ c5 := Real.sqrt_nonneg _
      have e1' : |meanH b σ (h / 2) f x₀ (2 * n) - ellH b σ (h / 2) f x₀|
          ≤ K * Real.exp (-(a * h) * n) * c5 :=
        e1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK) hc5)
      have : meanH b σ (h / 2) f x₀ (2 * n) - meanH b σ h f x₀ n
          - (ellH b σ (h / 2) f x₀ - ellH b σ h f x₀)
          = (meanH b σ (h / 2) f x₀ (2 * n) - ellH b σ (h / 2) f x₀)
            - (meanH b σ h f x₀ n - ellH b σ h f x₀) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      have : K * Real.exp (-((α - h * L ^ 2 / 2) * h) * n) * c5 = K * Real.exp (-(a * h) * n) * c5 := rfl
      linarith)
  refine key.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hTτ).le
  have hs := sum_stepW_exp_le H.hh hτT.le ha0
  have : ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * (2 * K * c5 * Real.exp (-(a * h) * n))
      = 2 * K * c5 * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * Real.exp (-(a * h) * n) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hs (by have := K.2; positivity)

theorem mean_level0_dev {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    |∫ ω, lev0Avg b σ f x₀ h τ T (incr W h ω) ∂P - ellH b σ h f x₀|
      ≤ (T - τ)⁻¹ * (K * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)
          * (Real.exp ((α - h * L ^ 2 / 2) * h) * Real.exp (-((α - h * L ^ 2 / 2) * τ))
            / (α - h * L ^ 2 / 2))) := by
  rw [integral_lev0Avg_incr hW H hf x₀ τ T]
  set a := α - h * L ^ 2 / 2 with ha
  have ha0 : 0 < a := H.rate_pos
  set c5 := Real.sqrt (5 * Upsilon2Sq b σ α L x₀)
  have hTτ : 0 < T - τ := by linarith
  have key := avg_dev (stepW h τ T) (fun n => meanH b σ h f x₀ n)
    (fun n => K * c5 * Real.exp (-(a * h) * n)) (⌊T / h⌋₊ + 1) hTτ
    (stepW_nonneg hτT.le) (sum_stepW H.hh hτT.le) (ellH b σ h f x₀)
    (fun n => by
      have e2 := (ellH_spec (σ := σ) H hσ hf x₀).2 n
      have : K * Real.exp (-((α - h * L ^ 2 / 2) * h) * n) * c5 = K * c5 * Real.exp (-(a * h) * n) := by
        rw [ha]; ring
      linarith)
  refine key.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hTτ).le
  have hs := sum_stepW_exp_le H.hh hτT.le ha0
  have : ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * (K * c5 * Real.exp (-(a * h) * n))
      = K * c5 * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * Real.exp (-(a * h) * n) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hs (by have := K.2; positivity)

end mean

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz

theorem lipConst_spec {d : ℕ} {f : SDEState d → ℝ} (hf : ∃ K, LipschitzWith K f) :
    0 ≤ MLLangevin.ConvexA1.lipConst f ∧
      ∀ x y, |f x - f y| ≤ MLLangevin.ConvexA1.lipConst f * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := hf
  set S := {K : ℝ | 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * ‖x - y‖}
  have hne : S.Nonempty := ⟨K, K.2, fun x y => by
    have := hK.dist_le_mul x y; rwa [Real.dist_eq, dist_eq_norm] at this⟩
  have hbdd : BddBelow S := ⟨0, fun k hk => hk.1⟩
  refine ⟨le_csInf hne fun k hk => hk.1, fun x y => ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    subst hxy; simp
  · have : |f x - f y| / ‖x - y‖ ≤ MLLangevin.ConvexA1.lipConst f :=
      le_csInf hne fun k hk => (div_le_iff₀ hpos).mpr (hk.2 x y)
    exact (div_le_iff₀ hpos).mp this

theorem lipConst_lip {d : ℕ} {f : SDEState d → ℝ} (hf : ∃ K, LipschitzWith K f) :
    LipschitzWith ⟨MLLangevin.ConvexA1.lipConst f, (lipConst_spec hf).1⟩ f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact (lipConst_spec hf).2 x y

theorem intervalIntegrable_step (g : ℕ → ℝ) {h τ T : ℝ} (hh : 0 < h) (hτT : τ ≤ T) :
    IntervalIntegrable (fun s => g ⌊s / h⌋₊) MeasureTheory.volume τ T := by
  set N := ⌊T / h⌋₊ + 1 with hN
  have hI : IntervalIntegrable (fun s => ∑ n ∈ Finset.range N,
      (if ⌊s / h⌋₊ = n then (1 : ℝ) else 0) * g n) MeasureTheory.volume τ T :=
    by
      have hI0 := IntervalIntegrable.sum (Finset.range N) fun n _ =>
        (intervalIntegrable_ind h τ T n).mul_const (g n)
      have e : (∑ n ∈ Finset.range N, fun s : ℝ => (if ⌊s / h⌋₊ = n then (1 : ℝ) else 0) * g n)
          = fun s => ∑ n ∈ Finset.range N, (if ⌊s / h⌋₊ = n then (1 : ℝ) else 0) * g n := by
        funext s; simp only [Finset.sum_apply]
      rwa [e] at hI0
  refine hI.congr ?_
  intro s hs
  have hs' := Set.uIoc_subset_uIcc hs
  rw [Set.uIcc_of_le hτT] at hs'
  have hlt : ⌊s / h⌋₊ < N := by
    rw [hN, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right hs'.2 hh.le)
  show ∑ n ∈ Finset.range N, (if ⌊s / h⌋₊ = n then (1 : ℝ) else 0) * g n = g ⌊s / h⌋₊
  rw [Finset.sum_eq_single ⌊s / h⌋₊]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hn; exact absurd (Finset.mem_range.2 hlt) hn

section estim
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {σ : ℝ}
  {f : SDEState d → ℝ}

theorem level_eq (x₀ : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (ω : Ω) {h τ T : ℝ}
    (hh : 0 < h) (hτT : τ ≤ T) :
    (T - τ)⁻¹ * ∫ s in τ..T, (f (eulerChain b σ (h / 2) x₀ W (2 * ⌊s / h⌋₊) ω)
        - f (eulerChain b σ h x₀ W ⌊s / h⌋₊ ω))
      = levAvg b σ f x₀ h τ T (incr W (h / 2) ω) := by
  unfold levAvg
  rw [step_integral (fun n => f (eulerChain b σ (h / 2) x₀ W (2 * n) ω)
    - f (eulerChain b σ h x₀ W n ω)) hh hτT]
  simp_rw [levD_incr]

theorem level0_eq (x₀ : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (ω : Ω) {h τ T : ℝ}
    (hh : 0 < h) (hτT : τ ≤ T) :
    (T - τ)⁻¹ * ∫ s in τ..T, f (eulerChain b σ h x₀ W ⌊s / h⌋₊ ω)
      = lev0Avg b σ f x₀ h τ T (incr W h ω) := by
  unfold lev0Avg
  rw [step_integral (fun n => f (eulerChain b σ h x₀ W n ω)) hh hτT]
  simp_rw [eulerChain_eq_incr]

theorem estimator_eq (x₀ : SDEState d) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (R : ℕ) {τ : ℝ} {T : ℕ → ℝ}
    (hτT : ∀ r ≤ R, τ ≤ T r) (hτ0 : τ < T 0) (B : ℕ → ℝ≥0 → Ω → SDEState d) (ω : Ω) :
    estimator b σ x₀ γ₀ R τ T B f ω
      = lev0Avg b σ f x₀ γ₀ τ (T 0) (incr (B 0) γ₀ ω)
        + ∑ j ∈ Finset.range R, levAvg b σ f x₀ (γ₀ / 2 ^ j) τ (T (1 + j))
            (incr (B (1 + j)) (γ₀ / 2 ^ j / 2) ω) := by
  unfold estimator
  rw [intervalIntegral.integral_add (intervalIntegrable_step
      (fun n => f (eulerChain b σ γ₀ x₀ (B 0) n ω)) hγ₀ (hτT 0 (Nat.zero_le _))) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt hτ0)), one_mul]
  congr 1
  · exact level0_eq x₀ (B 0) ω hγ₀ (hτT 0 (Nat.zero_le _))
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjR : 1 + j ≤ R := by have := Finset.mem_range.mp hj; omega
  have e1 : 1 + j - 1 = j := by omega
  have e2 : γ₀ / 2 ^ (1 + j) = γ₀ / 2 ^ j / 2 := by rw [pow_add]; ring
  rw [e1, e2]
  exact level_eq x₀ (B (1 + j)) ω (by positivity) (hτT (1 + j) hjR)

theorem enorm_const_eLpNorm {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) :
    eLpNorm (fun _ : Ω => c) 2 P = ENNReal.ofReal |c| := by
  rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ,
    ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs]

theorem l2_assembly {P : Measure Ω} [IsProbabilityMeasure P] (A0 AR : Ω → ℝ) (A : ℕ → Ω → ℝ)
    (s : Finset ℕ) (m0 c : ℝ) (mA : ℕ → ℝ)
    (h0 : AEStronglyMeasurable A0 P) (hR : AEStronglyMeasurable AR P)
    (hA : ∀ r, AEStronglyMeasurable (A r) P) (v0 vR β : ℝ) (v : ℕ → ℝ)
    (b0 : eLpNorm (fun ω => A0 ω - m0) 2 P ≤ ENNReal.ofReal v0)
    (bA : ∀ r ∈ s, eLpNorm (fun ω => A r ω - mA r) 2 P ≤ ENNReal.ofReal (v r))
    (bR : eLpNorm (fun ω => AR ω - 0) 2 P ≤ ENNReal.ofReal vR)
    (hβ : |m0 + ∑ r ∈ s, mA r - c| ≤ β) (hv0 : 0 ≤ v0) (hv : ∀ r ∈ s, 0 ≤ v r) (hvR : 0 ≤ vR) :
    eLpNorm (fun ω => A0 ω + (∑ r ∈ s, A r ω + AR ω) - c) 2 P
      ≤ ENNReal.ofReal (v0 + ∑ r ∈ s, v r + vR + β) := by
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans hβ
  have e : (fun ω => A0 ω + (∑ r ∈ s, A r ω + AR ω) - c)
      = (fun ω => A0 ω - m0) + (∑ r ∈ s, fun ω => A r ω - mA r) + (fun ω => AR ω - 0)
        + (fun _ => m0 + ∑ r ∈ s, mA r - c) := by
    funext ω
    simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_sub_distrib]
    ring
  rw [e]
  have m1 : AEStronglyMeasurable (fun ω => A0 ω - m0) P := h0.sub aestronglyMeasurable_const
  have m2 : AEStronglyMeasurable (∑ r ∈ s, fun ω => A r ω - mA r) P :=
    Finset.aestronglyMeasurable_sum _ fun r _ => (hA r).sub aestronglyMeasurable_const
  have m3 : AEStronglyMeasurable (fun ω => AR ω - 0) P := hR.sub aestronglyMeasurable_const
  have hsum : eLpNorm (∑ r ∈ s, fun ω => A r ω - mA r) 2 P ≤ ENNReal.ofReal (∑ r ∈ s, v r) := by
    refine (eLpNorm_sum_le (fun r _ => (hA r).sub aestronglyMeasurable_const) (by norm_num)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg hv]
    exact Finset.sum_le_sum bA
  calc eLpNorm ((fun ω => A0 ω - m0) + (∑ r ∈ s, fun ω => A r ω - mA r) + (fun ω => AR ω - 0)
        + (fun _ => m0 + ∑ r ∈ s, mA r - c)) 2 P
      ≤ eLpNorm ((fun ω => A0 ω - m0) + (∑ r ∈ s, fun ω => A r ω - mA r) + (fun ω => AR ω - 0)) 2 P
        + eLpNorm (fun _ : Ω => m0 + ∑ r ∈ s, mA r - c) 2 P :=
        eLpNorm_add_le ((m1.add m2).add m3) aestronglyMeasurable_const (by norm_num)
    _ ≤ (eLpNorm ((fun ω => A0 ω - m0) + (∑ r ∈ s, fun ω => A r ω - mA r)) 2 P
          + eLpNorm (fun ω => AR ω - 0) 2 P) + ENNReal.ofReal β := by
        gcongr
        · exact eLpNorm_add_le (m1.add m2) m3 (by norm_num)
        · rw [enorm_const_eLpNorm]; exact ENNReal.ofReal_le_ofReal hβ
    _ ≤ ((eLpNorm (fun ω => A0 ω - m0) 2 P + eLpNorm (∑ r ∈ s, fun ω => A r ω - mA r) 2 P)
          + ENNReal.ofReal vR) + ENNReal.ofReal β := by
        gcongr
        exact eLpNorm_add_le m1 m2 (by norm_num)
    _ ≤ ((ENNReal.ofReal v0 + ENNReal.ofReal (∑ r ∈ s, v r)) + ENNReal.ofReal vR)
          + ENNReal.ofReal β := by gcongr
    _ = ENNReal.ofReal (v0 + ∑ r ∈ s, v r + vR + β) := by
        have hS := Finset.sum_nonneg hv
        rw [ENNReal.ofReal_add (by positivity) hβ0, ENNReal.ofReal_add (by positivity) hvR,
          ENNReal.ofReal_add hv0 hS]

end estim

end

section


theorem two_rpow_neg (r : ℕ) : (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)) = ((2 * Real.sqrt 2) ^ r)⁻¹ := by
  have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [show -(3 / 2) * (r : ℝ) = -((3 / 2) * r) by ring, Real.rpow_neg (by norm_num),
    Real.rpow_mul (by norm_num), Real.rpow_natCast, h32]

theorem R_facts {y : ℝ} (hy : 1 < y) :
    1 ≤ ⌈Real.logb 2 y⌉₊ ∧ (2 : ℝ) ^ (⌈Real.logb 2 y⌉₊ - 1) < y ∧ y ≤ 2 ^ ⌈Real.logb 2 y⌉₊ := by
  have hl : 0 < Real.logb 2 y := Real.logb_pos (by norm_num) hy
  have hR : 1 ≤ ⌈Real.logb 2 y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hl).ne'
  refine ⟨hR, ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one hl.le
    rw [← Real.rpow_natCast, ← Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
    push_cast [hR]
    linarith
  · rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    exact Nat.le_ceil _

theorem geom_le {q : ℝ} (hq : 1 < q) (n : ℕ) : ∑ i ∈ Finset.range n, q ^ i ≤ q ^ n / (q - 1) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul]; linarith

/-- The warm start: `e^{ατ} = Υ^{1/4}/ε`. -/
theorem tau_facts {Y α ε : ℝ} (hY : 1 ≤ Y) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε < 1) :
    let τ := α⁻¹ * |Real.log ε| + (2 * α)⁻¹ * Real.log (Real.sqrt Y)
    0 ≤ τ ∧ Real.exp (α * τ) = Real.sqrt (Real.sqrt Y) / ε ∧
      Real.log (Real.sqrt Y * ε⁻¹ ^ 2) = 2 * (α * τ) := by
  intro τ
  have hlε : Real.log ε < 0 := Real.log_neg hε hε1
  have hsY : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY
  have hlY : 0 ≤ Real.log (Real.sqrt Y) := Real.log_nonneg hsY
  have hατ : α * τ = -Real.log ε + Real.log (Real.sqrt Y) / 2 := by
    simp only [τ]; rw [abs_of_neg hlε]; field_simp; try ring
  refine ⟨by simp only [τ]; positivity, ?_, ?_⟩
  · rw [hατ, Real.exp_add, Real.exp_neg, Real.exp_log hε, Real.sqrt_eq_rpow (Real.sqrt Y),
      Real.rpow_def_of_pos (by linarith)]
    rw [div_eq_inv_mul, mul_comm]; congr 1; ring_nf
  · rw [hατ, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
    push_cast; ring

/-- The horizon conditions `τ < T_R` and `2τ ≤ T_r` for `r ≤ R − 1`. -/
theorem T_facts {c ℓ α y τ : ℝ} (m : ℕ) (hα : 0 < α) (hℓ : 0 < ℓ) (hτ : 0 ≤ τ)
    (hy : (2 : ℝ) ^ m < y) (hc : c = ℓ * y ^ 2 / α)
    (hτy : 2 * Real.sqrt 2 * (α * τ) ≤ ℓ * Real.sqrt y) :
    τ < c / (2 * Real.sqrt 2) ^ (m + 1) ∧ ∀ r ≤ m, 2 * τ ≤ c / (2 * Real.sqrt 2) ^ r := by
  have hs2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hy0 : 0 < y := lt_of_le_of_lt (by positivity) hy
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hpow : (2 * Real.sqrt 2) ^ (m + 1) < 2 * Real.sqrt 2 * (y * Real.sqrt y) := by
    rw [pow_succ, mul_pow, mul_comm]
    have e : Real.sqrt 2 ^ m = Real.sqrt ((2 : ℝ) ^ m) := by
      refine ((Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr ?_).symm
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    rw [e]
    have h1 : Real.sqrt ((2 : ℝ) ^ m) < Real.sqrt y := Real.sqrt_lt_sqrt (by positivity) hy
    have : (2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m) < y * Real.sqrt y :=
      mul_lt_mul hy h1.le (Real.sqrt_pos.mpr (by positivity)) hy0.le
    nlinarith [Real.sqrt_nonneg 2]
  have key : c / (2 * Real.sqrt 2 * (y * Real.sqrt y)) = ℓ * Real.sqrt y / (2 * Real.sqrt 2 * α) := by
    have hy2 : y ^ 2 = y * Real.sqrt y * Real.sqrt y := by
      rw [mul_assoc, Real.mul_self_sqrt hy0.le]; ring
    rw [hc, hy2]
    field_simp
  have hc0 : 0 < c := by rw [hc]; positivity
  have hτ' : τ ≤ ℓ * Real.sqrt y / (2 * Real.sqrt 2 * α) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hTR : ℓ * Real.sqrt y / (2 * Real.sqrt 2 * α) < c / (2 * Real.sqrt 2) ^ (m + 1) := by
    rw [← key]; exact div_lt_div_of_pos_left hc0 (by positivity) hpow
  refine ⟨lt_of_le_of_lt hτ' hTR, fun r hr => ?_⟩
  have hmono : c / (2 * Real.sqrt 2) ^ m ≤ c / (2 * Real.sqrt 2) ^ r :=
    div_le_div_of_nonneg_left hc0.le (by positivity)
      (pow_le_pow_right₀ (by nlinarith) hr)
  have hm1 : c / (2 * Real.sqrt 2) ^ m = 2 * Real.sqrt 2 * (c / (2 * Real.sqrt 2) ^ (m + 1)) := by
    rw [pow_succ]; field_simp
  have : 2 * τ ≤ 2 * Real.sqrt 2 * τ := by nlinarith
  have : 2 * Real.sqrt 2 * τ ≤ 2 * Real.sqrt 2 * (c / (2 * Real.sqrt 2) ^ (m + 1)) :=
    mul_le_mul_of_nonneg_left (lt_of_le_of_lt hτ' hTR).le (by positivity)
  linarith

theorem exp_mul_le_bern {x y : ℝ} (hx : 1 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {c : ℝ}
    (hc : Real.exp c = x) : Real.exp (c * y) ≤ 1 + y * x := by
  rw [Real.exp_mul, hc]
  have := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hy0 hy1
  rw [show 1 + (x - 1) = x by ring] at this
  nlinarith

/-- One transient term. -/
theorem trans_term {Y α L ℓ ε τ x K h T' : ℝ} (r : ℕ) (hY : 1 ≤ Y) (hα : 0 < α) (hα1 : α ≤ 1)
    (hℓ : 1 / 2 ≤ ℓ) (hε : 0 < ε) (hτ : 0 ≤ τ) (hx : Real.exp (α * τ) = x)
    (hxY : x ^ 2 * ε ^ 2 = Real.sqrt Y) (hK : 0 ≤ K) (hh : 0 < h) (hh1 : h ≤ 1 / 2)
    (hlam : h * (L ^ 2 / α) ≤ (1 / 2) ^ r)
    (hT : T' = Y * ℓ / α * ε⁻¹ ^ 2 * ((2 * Real.sqrt 2) ^ r)⁻¹) (h2τ : 2 * τ ≤ T') :
    (T' - τ)⁻¹ * (2 * K * Real.sqrt (5 * Y)
        * (Real.exp ((α - h * L ^ 2 / 2) * h) * Real.exp (-((α - h * L ^ 2 / 2) * τ))
          / (α - h * L ^ 2 / 2)))
      ≤ 24 * Real.sqrt 5 * K / ℓ * ((2 * Real.sqrt 2) ^ r / x ^ 3
          + Real.sqrt 2 ^ r / (2 * x ^ 2)) := by
  set lam := L ^ 2 / α with hlamdef
  have hL : h * L ^ 2 / 2 = α * (h * lam / 2) := by rw [hlamdef]; field_simp
  have hlam0 : 0 ≤ h * lam := by rw [hlamdef]; positivity
  have hr1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set a := α - h * L ^ 2 / 2 with ha
  have ha2 : α / 2 ≤ a := by rw [ha, hL]; nlinarith
  have ha0 : 0 < a := by linarith
  have haα : a ≤ α := by rw [ha, hL]; nlinarith
  have hx1 : 1 ≤ x := by rw [← hx]; exact Real.one_le_exp (by positivity)
  have hx0 : 0 < x := by linarith
  -- factor bounds
  have F3 : Real.exp (a * h) ≤ 3 := by
    have : a * h ≤ 1 := by nlinarith
    calc Real.exp (a * h) ≤ Real.exp 1 := Real.exp_le_exp.mpr this
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  set y : ℝ := (1 / 2) ^ (r + 1) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hhy : h * lam / 2 ≤ y := by rw [hy, pow_succ]; linarith
  have F4 : Real.exp (-(a * τ)) ≤ x⁻¹ + y := by
    have e : -(a * τ) = -(α * τ) + (α * τ) * (h * lam / 2) := by rw [ha, hL]; ring
    rw [e, Real.exp_add, Real.exp_neg, hx]
    have h1 : Real.exp ((α * τ) * (h * lam / 2)) ≤ Real.exp ((α * τ) * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhy (by positivity))
    have h2 := exp_mul_le_bern hx1 hy0 hy1 hx
    calc x⁻¹ * Real.exp (α * τ * (h * lam / 2)) ≤ x⁻¹ * (1 + y * x) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = x⁻¹ + y := by field_simp
  have F5 : 1 / a ≤ 2 / α := by
    rw [div_le_div_iff₀ ha0 hα]; linarith
  have hT0 : 0 < T' := by rw [hT]; positivity
  have F1 : (T' - τ)⁻¹ ≤ 2 / T' := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hT0]; linarith
  have hsY : Real.sqrt (5 * Y) = Real.sqrt 5 * (x ^ 2 * ε ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), hxY]
  have hY4 : Y = (x ^ 2 * ε ^ 2) ^ 2 := by rw [hxY, Real.sq_sqrt (by linarith)]
  calc (T' - τ)⁻¹ * (2 * K * Real.sqrt (5 * Y) * (Real.exp (a * h) * Real.exp (-(a * τ)) / a))
      = (T' - τ)⁻¹ * (2 * K * Real.sqrt (5 * Y) * (Real.exp (a * h) * Real.exp (-(a * τ)) * (1 / a))) := by
        rw [mul_one_div]
    _ ≤ (2 / T') * (2 * K * Real.sqrt (5 * Y) * (3 * (x⁻¹ + y) * (2 / α))) := by
        gcongr
    _ = 24 * Real.sqrt 5 * K / ℓ * ((2 * Real.sqrt 2) ^ r / x ^ 3 + Real.sqrt 2 ^ r / (2 * x ^ 2)) := by
        rw [hT, hsY, hY4, hy]
        have hs : (2 * Real.sqrt 2) ^ r = 2 ^ r * Real.sqrt 2 ^ r := mul_pow _ _ _
        rw [hs]
        have hℓ0 : 0 < ℓ := by linarith
        have h12 : (1 / 2 : ℝ) ^ r * 2 ^ r = 1 := by rw [← mul_pow]; norm_num
        field_simp
        linear_combination (K * x * 24) * h12

/-- Summing the transient terms over the levels `r ≤ R − 1 = m`. -/
theorem trans_sum {x ε : ℝ} (m : ℕ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hxε : 1 ≤ ε * x)
    (hm : (2 : ℝ) ^ m < x ^ 2 * ε) :
    ∑ r ∈ Finset.range (m + 1), ((2 * Real.sqrt 2) ^ r / x ^ 3 + Real.sqrt 2 ^ r / (2 * x ^ 2))
      ≤ 4 * ε := by
  have hs2 : 1.4 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx0 : 0 < x := by
    by_contra hx; push_neg at hx; nlinarith
  set u : ℝ := 2 ^ m with hu
  have hu0 : 0 < u := by positivity
  have hsu : Real.sqrt 2 ^ m = Real.sqrt u := by
    refine ((Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr ?_).symm
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hsu' : Real.sqrt u < x * Real.sqrt ε := by
    rw [← Real.sqrt_sq hx0.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_lt_sqrt hu0.le hm
  have hse : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hse0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have hsu0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have g1 := geom_le (q := 2 * Real.sqrt 2) (by nlinarith) (m + 1)
  have g2 := geom_le (q := Real.sqrt 2) (by nlinarith) (m + 1)
  have e1 : (2 * Real.sqrt 2) ^ (m + 1) = 2 * Real.sqrt 2 * (u * Real.sqrt u) := by
    rw [pow_succ, mul_pow, hsu, hu]; ring
  have e2 : Real.sqrt 2 ^ (m + 1) = Real.sqrt 2 * Real.sqrt u := by rw [pow_succ, hsu]; ring
  rw [e1] at g1; rw [e2] at g2
  have hb1 : u * Real.sqrt u ≤ x ^ 3 * ε := by
    have : u * Real.sqrt u ≤ (x ^ 2 * ε) * (x * Real.sqrt ε) :=
      mul_le_mul hm.le hsu'.le hsu0 (by positivity)
    have : (x ^ 2 * ε) * (x * Real.sqrt ε) ≤ x ^ 3 * ε := by
      have : x ^ 3 * ε * Real.sqrt ε ≤ x ^ 3 * ε * 1 := mul_le_mul_of_nonneg_left hse (by positivity)
      nlinarith
    linarith
  have t1 : (∑ i ∈ Finset.range (m + 1), (2 * Real.sqrt 2) ^ i) / x ^ 3 ≤ 2 * ε := by
    rw [div_le_iff₀ (by positivity)]
    refine g1.trans ?_
    rw [div_le_iff₀ (by nlinarith)]
    have : 2 * Real.sqrt 2 * (u * Real.sqrt u) ≤ 2 * Real.sqrt 2 * (x ^ 3 * ε) :=
      mul_le_mul_of_nonneg_left hb1 (by positivity)
    have : 0 ≤ x ^ 3 * ε := by positivity
    nlinarith
  have t2 : (∑ i ∈ Finset.range (m + 1), Real.sqrt 2 ^ i) / (2 * x ^ 2) ≤ 2 * ε := by
    rw [div_le_iff₀ (by positivity)]
    refine g2.trans ?_
    rw [div_le_iff₀ (by nlinarith)]
    have h1 : Real.sqrt 2 * Real.sqrt u ≤ Real.sqrt 2 * x := by
      have : Real.sqrt u ≤ x := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : x ≤ x * (ε * x) := by nlinarith
    nlinarith
  linarith

/-- Level-0 standard deviation. -/
theorem var0_term {Y α ℓ ε τ K T' : ℝ} (hY : 1 ≤ Y) (hα : 0 < α) (hℓ : 1 / 2 ≤ ℓ) (hε : 0 < ε)
    (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hT : T' = Y * ℓ / α * ε⁻¹ ^ 2) (h2τ : 2 * τ ≤ T') :
    Real.sqrt (20 * K ^ 2 * Y / (α * (T' - τ))) ≤ 9 * K * ε := by
  have hT0 : 0 < T' := by rw [hT]; have : 0 < ℓ := by linarith
                          positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by nlinarith)]
  have hℓ0 : 0 < ℓ := by linarith
  have e : α * T' * ε ^ 2 = Y * ℓ := by rw [hT]; field_simp
  have : 20 * K ^ 2 * Y ≤ 81 * K ^ 2 * ε ^ 2 * (α * T' / 2) := by
    have : 81 * K ^ 2 * ε ^ 2 * (α * T' / 2) = 81 / 2 * K ^ 2 * (Y * ℓ) := by rw [← e]; ring
    rw [this]
    have hKY : 0 ≤ K ^ 2 * Y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hℓ hKY]
  have : α * T' / 2 ≤ α * (T' - τ) := by nlinarith
  nlinarith [sq_nonneg (K * ε)]

/-- Level-`(1+j)` standard deviation, `j ≤ R − 2`. -/
theorem varj_term {Y α L ℓ ε τ K γ₀ T' : ℝ} (j : ℕ) (hY : 1 ≤ Y) (hα : 0 < α)
    (hℓ : 1 / 2 ≤ ℓ) (hℓd : ℓ = Real.log γ₀⁻¹) (hε : 0 < ε) (hK : 0 ≤ K) (hτ : 0 ≤ τ)
    (hγ : 0 < γ₀) (hγ1 : γ₀ ≤ 1 / 2) (hγl : γ₀ * (L ^ 2 / α) ≤ 1 / 2)
    (hT : T' = Y * ℓ / α * ε⁻¹ ^ 2 * ((2 * Real.sqrt 2) ^ (1 + j))⁻¹) (h2τ : 2 * τ ≤ T') :
    Real.sqrt (46 * (γ₀ / 2 ^ j) * K ^ 2 * ((γ₀ / 2 ^ j) * (L ^ 2 / α)) * Y
        * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / (γ₀ / 2 ^ j))) / (α * (T' - τ)))
      ≤ Real.sqrt 920 * K * ε * ((1 + j) * Real.sqrt (Real.sqrt 2 / 2) ^ j) := by
  set lam := L ^ 2 / α with hlam
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  set h := γ₀ / 2 ^ j with hh
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hh0 : 0 < h := by positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hT0 : 0 < T' := by rw [hT]; positivity
  -- pieces
  have p1 : h * lam ≤ (1 / 2) * (2 ^ j)⁻¹ := by
    rw [hh, div_mul_eq_mul_div, div_le_iff₀ h2j]; field_simp; linarith
  have p2 : h * max lam 1 ≤ (1 / 2) * (2 ^ j)⁻¹ := by
    rw [mul_max_of_nonneg _ _ hh0.le, mul_one]
    refine max_le p1 ?_
    rw [hh, div_le_iff₀ h2j]; field_simp; linarith
  have p3 : 4 + 2 * Real.log (1 / h) ≤ 4 + 2 * (j + ℓ) := by
    have : Real.log (1 / h) = j * Real.log 2 + ℓ := by
      rw [hh, one_div_div, Real.log_div (by positivity) hγ.ne', Real.log_pow, hℓd, Real.log_inv]
      ring
    rw [this]
    have := Real.log_two_lt_d9
    have : (j : ℝ) * Real.log 2 ≤ j := by
      have : Real.log 2 ≤ 1 := by linarith
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    linarith
  have hlog0 : 0 ≤ 4 + 2 * Real.log (1 / h) := by
    have : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by
      rw [hh, one_div_div, le_div_iff₀ hγ]
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      linarith)
    linarith
  have e : α * T' * ε ^ 2 * (2 * Real.sqrt 2) ^ (1 + j) = Y * ℓ := by rw [hT]; field_simp
  set q := Real.sqrt 2 / 2 with hq
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by norm_num)]
    nlinarith [Real.sqrt_nonneg 2]
  have hρ : Real.sqrt q ^ j * Real.sqrt q ^ j = q ^ j := by
    rw [← mul_pow, Real.mul_self_sqrt hq0]
  have hw : (1 / 2 : ℝ) * (2 ^ j)⁻¹ = ((2 : ℝ) ^ (1 + j))⁻¹ := by
    rw [pow_add, pow_one, mul_inv]; ring
  have h22 : (2 * Real.sqrt 2) ^ (1 + j) * (((1 / 2) * (2 ^ j)⁻¹) * ((1 / 2) * (2 ^ j)⁻¹)) = q ^ (1 + j) := by
    rw [hw, hq, mul_pow, div_pow]
    have : (0 : ℝ) < 2 ^ (1 + j) := by positivity
    field_simp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by nlinarith)]
  -- numerator bound
  have hnum : 46 * h * K ^ 2 * (h * lam) * Y * max lam 1 * (4 + 2 * Real.log (1 / h))
      ≤ 46 * K ^ 2 * Y * (((1 / 2) * (2 ^ j)⁻¹) * ((1 / 2) * (2 ^ j)⁻¹)) * (4 + 2 * (j + ℓ)) := by
    have : 46 * h * K ^ 2 * (h * lam) * Y * max lam 1 * (4 + 2 * Real.log (1 / h))
        = 46 * K ^ 2 * Y * ((h * max lam 1) * (h * lam)) * (4 + 2 * Real.log (1 / h)) := by ring
    rw [this]
    have hp : (h * max lam 1) * (h * lam) ≤ ((1 / 2) * (2 ^ j)⁻¹) * ((1 / 2) * (2 ^ j)⁻¹) :=
      mul_le_mul p2 p1 (by positivity) (by positivity)
    gcongr
  refine hnum.trans ?_
  have hT2 : α * T' / 2 ≤ α * (T' - τ) := by nlinarith
  -- target: RHS ≥ (√920 K ε (1+j) ρ^j)² α T'/2
  have hρq : (Real.sqrt 920 * K * ε * ((1 + j) * Real.sqrt q ^ j)) ^ 2
      = 920 * K ^ 2 * ε ^ 2 * (1 + j) ^ 2 * q ^ j := by
    rw [show (Real.sqrt 920 * K * ε * ((1 + j) * Real.sqrt q ^ j)) ^ 2
      = (Real.sqrt 920) ^ 2 * K ^ 2 * ε ^ 2 * (1 + j) ^ 2 * (Real.sqrt q ^ j * Real.sqrt q ^ j) by ring,
      hρ, Real.sq_sqrt (by norm_num)]
  rw [hρq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hT2 (by positivity))
  -- 46 K² Y w (4+2j+2ℓ) ≤ 920 K² ε² (1+j)² q^j · αT'/2, using Y = αT'ε²(2√2)^{1+j}/ℓ
  set W : ℝ := ((1 / 2) * (2 ^ j)⁻¹) * ((1 / 2) * (2 ^ j)⁻¹) with hW
  have hYe : Y = α * T' * ε ^ 2 * (2 * Real.sqrt 2) ^ (1 + j) / ℓ := by
    rw [e]; field_simp
  have hY' : Y * W = α * T' * ε ^ 2 * q ^ (1 + j) / ℓ := by
    rw [← h22, hYe]; ring
  have hqj : q ^ (1 + j) ≤ q ^ j := by
    rw [pow_add, pow_one]; exact mul_le_of_le_one_left (by positivity) hq1
  have hj : (4 + 2 * (j + ℓ)) / ℓ ≤ 10 * (1 + j) ^ 2 := by
    rw [div_le_iff₀ hℓ0]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have h1 : (1 + 2 * (j : ℝ)) * ℓ ≤ (1 + j) ^ 2 * ℓ :=
      mul_le_mul_of_nonneg_right (by
        have := sq_nonneg (j : ℝ)
        linarith [show ((1 : ℝ) + j) ^ 2 = 1 + 2 * j + j ^ 2 by ring]) hℓ0.le
    have h2 : (j : ℝ) * (1 / 2) ≤ j * ℓ := mul_le_mul_of_nonneg_left hℓ hj0
    have h3 : (1 + 2 * (j : ℝ)) * ℓ = ℓ + 2 * (j * ℓ) := by ring
    linarith
  have : 46 * K ^ 2 * Y * W * (4 + 2 * (j + ℓ))
      = 46 * K ^ 2 * (α * T' * ε ^ 2) * q ^ (1 + j) * ((4 + 2 * (j + ℓ)) / ℓ) := by
    rw [show 46 * K ^ 2 * Y * W * (4 + 2 * (j + ℓ)) = 46 * K ^ 2 * (Y * W) * (4 + 2 * (j + ℓ)) by ring,
      hY']
    ring
  rw [this]
  have hA : 0 ≤ α * T' * ε ^ 2 := by positivity
  calc 46 * K ^ 2 * (α * T' * ε ^ 2) * q ^ (1 + j) * ((4 + 2 * (j + ℓ)) / ℓ)
      ≤ 46 * K ^ 2 * (α * T' * ε ^ 2) * q ^ j * (10 * (1 + j) ^ 2) := by
        gcongr
    _ = 920 * K ^ 2 * ε ^ 2 * (1 + j) ^ 2 * q ^ j * (α * T' / 2) := by ring

theorem hlamY {γ₀ lam Y ε : ℝ} (m : ℕ) (hγ : 0 < γ₀) (hlam : 0 ≤ lam) (hγl : γ₀ * lam ≤ 1 / 2)
    (hε : 0 < ε) (hY : Real.sqrt Y / ε ≤ 2 ^ (m + 1)) :
    γ₀ / 2 ^ m * lam * Real.sqrt Y ≤ ε := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_iff₀ hε, pow_succ] at hY
  have e : γ₀ / 2 ^ m * lam * Real.sqrt Y = (γ₀ * lam) * (Real.sqrt Y / 2 ^ m) := by ring
  rw [e]
  have : Real.sqrt Y / 2 ^ m ≤ 2 * ε := by rw [div_le_iff₀ h2]; linarith
  calc (γ₀ * lam) * (Real.sqrt Y / 2 ^ m) ≤ (1 / 2) * (2 * ε) :=
        mul_le_mul hγl this (by positivity) (by norm_num)
    _ = ε := by ring

theorem varR_term {γ₀ L α Y ε K : ℝ} (m : ℕ) (hγ : 0 < γ₀) (hα : 0 < α) (hY : 0 ≤ Y)
    (hγl : γ₀ * (L ^ 2 / α) ≤ 1 / 2) (hε : 0 < ε) (hK : 0 ≤ K)
    (hYR : Real.sqrt Y / ε ≤ 2 ^ (m + 1)) :
    Real.sqrt (K ^ 2 * ((γ₀ / 2 ^ m) ^ 2 * (L ^ 2 / α) ^ 2) * (5 * Y)) ≤ Real.sqrt 5 * K * ε := by
  have hb := hlamY m hγ (by positivity) hγl hε hYR
  have e : K ^ 2 * ((γ₀ / 2 ^ m) ^ 2 * (L ^ 2 / α) ^ 2) * (5 * Y)
      = (Real.sqrt 5 * K * (γ₀ / 2 ^ m * (L ^ 2 / α) * Real.sqrt Y)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hY]; ring
  rw [e, Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem bias_term {γ₀ L α Y ε K : ℝ} (m : ℕ) (hγ : 0 < γ₀) (hα : 0 < α)
    (hγl : γ₀ * (L ^ 2 / α) ≤ 1 / 2) (hε : 0 < ε) (hK : 0 ≤ K)
    (hYR : Real.sqrt Y / ε ≤ 2 ^ (m + 1)) :
    K * (2 * (γ₀ / 2 ^ m * ((L ^ 2 / α) * Real.sqrt (5 * Y)))) ≤ 2 * Real.sqrt 5 * K * ε := by
  have hb := hlamY m hγ (by positivity) hγl hε hYR
  rw [Real.sqrt_mul (by norm_num)]
  have e : K * (2 * (γ₀ / 2 ^ m * ((L ^ 2 / α) * (Real.sqrt 5 * Real.sqrt Y))))
      = 2 * Real.sqrt 5 * K * (γ₀ / 2 ^ m * (L ^ 2 / α) * Real.sqrt Y) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- The universal series constant. -/
noncomputable def serS : ℝ := ∑' j : ℕ, (1 + (j : ℝ)) * Real.sqrt (Real.sqrt 2 / 2) ^ j

theorem serS_bound (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 + (j : ℝ)) * Real.sqrt (Real.sqrt 2 / 2) ^ j ≤ serS := by
  set ρ := Real.sqrt (Real.sqrt 2 / 2)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by norm_num)]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : Summable (fun j : ℕ => (1 + (j : ℝ)) * ρ ^ j) := by
    have h1 := summable_geometric_of_lt_one hρ0 hρ1
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1)
    simp only [pow_one] at h2
    exact (h1.add h2).congr fun j => by ring
  exact hs.sum_le_tsum _ fun j _ => by positivity

theorem bias_combine (m0 e0 eB c : ℝ) (mA g E : ℕ → ℝ) (m : ℕ) (h0 : |m0 - g 0| ≤ e0)
    (hA : ∀ j ∈ Finset.range m, |mA j - (g (j + 1) - g j)| ≤ E j) (hc : |g m - c| ≤ eB) :
    |m0 + ∑ j ∈ Finset.range m, mA j - c| ≤ e0 + ∑ j ∈ Finset.range m, E j + eB := by
  have tel := Finset.sum_range_sub g m
  have e : m0 + ∑ j ∈ Finset.range m, mA j - c
      = (m0 - g 0) + ∑ j ∈ Finset.range m, (mA j - (g (j + 1) - g j)) + (g m - c) := by
    rw [Finset.sum_sub_distrib, tel]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 ?_)) hc)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hA)

end

section
open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

theorem cost_geom_bound (R : ℕ) (γ₀ c : ℝ) (hγ₀ : 0 < γ₀) (hc : 0 ≤ c) :
    cost R γ₀ (fun r : ℕ => c * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)))
      ≤ (1 / 2 + Real.sqrt 2) / (Real.sqrt 2 - 1) * (c / γ₀) := by
  set q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hsq : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
  have hqs : q = (Real.sqrt 2)⁻¹ := by
    rw [hq, hsq, Real.rpow_neg (by norm_num)]
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq1 : q < 1 := by rw [hqs]; exact inv_lt_one_of_one_lt₀ hs1
  have key : ∀ r : ℕ, 1 ≤ r → c * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)) / (γ₀ / 2 ^ r)
      + c * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)) / (γ₀ / 2 ^ (r - 1)) = (3 / 2) * (c / γ₀) * q ^ r := by
    intro r hr
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ (-(3 / 2) * ((k + 1 : ℕ) : ℝ)) * 2 ^ (k + 1) = q ^ (k + 1) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    generalize (2 : ℝ) ^ (-(3 / 2) * ((k + 1 : ℕ) : ℝ)) = A at h2 ⊢
    rw [div_div_eq_mul_div, div_div_eq_mul_div, ← h2, pow_succ]
    ring
  unfold cost
  simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
  rw [Finset.sum_congr rfl (fun r hr => key r (Finset.mem_Icc.mp hr).1), ← Finset.mul_sum]
  have hgeom : ∑ r ∈ Finset.Icc 1 R, q ^ r ≤ q / (1 - q) := by
    have : Finset.Icc 1 R = Finset.Ico 1 (R + 1) := rfl
    rw [this]
    simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := R + 1) hq0 hq1
  have hcg : 0 ≤ c / γ₀ := div_nonneg hc hγ₀.le
  have hval : 1 + 3 / 2 * (q / (1 - q)) = (1 / 2 + Real.sqrt 2) / (Real.sqrt 2 - 1) := by
    rw [hqs]
    have : Real.sqrt 2 - 1 ≠ 0 := by linarith
    have h0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    ring
  calc c / γ₀ + 3 / 2 * (c / γ₀) * ∑ r ∈ Finset.Icc 1 R, q ^ r
      ≤ c / γ₀ + 3 / 2 * (c / γ₀) * (q / (1 - q)) := by gcongr
    _ = (1 + 3 / 2 * (q / (1 - q))) * (c / γ₀) := by ring
    _ = _ := by rw [hval]

end


theorem final_trans {s k e ℓ : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k) (he : 0 ≤ e) (hℓ : 1 / 2 ≤ ℓ) :
    24 * s * k / ℓ * (4 * e) ≤ 192 * s * k * e := by
  have hℓ0 : 0 < ℓ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hℓ0]
  have hp : 0 ≤ s * k * e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hℓ hp]


end MLLangevin.ConvexA2

open MLLangevin.ConvexA2

theorem solution :
    ∃ C₁ : ℝ, ∀ {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℕ → ℝ≥0 → Ω → SDEState d), (∀ r, IsStandardBrownian P (B r)) →
      iIndepFun (fun r ω => fun t => B r t ω) P →
      ∀ (b : SDEState d → SDEState d) (L α σ : ℝ),
      (∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) → MLLangevin.ConvexA1.CondC b α → 0 < α → α ≤ min L 1 → C2Bounded b →
      0 < σ →
      ∀ (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d), (∀ x, IsAddSolution b σ (B 0) x (Xsol x)) →
      ∀ (π : Measure (SDEState d)), IsProbabilityMeasure π → IsInvDiffusion P Xsol π →
      ∀ f : SDEState d → ℝ, (∃ K, LipschitzWith K f) → Integrable f π →
      ∀ (x₀ : SDEState d) (γ₀ ε : ℝ), 0 < γ₀ → γ₀ ≤ min (α / (2 * L ^ 2)) (1 / 2) →
      0 < ε → ε < 1 →
      Real.sqrt 2 * Real.log (Real.sqrt (Upsilon2Sq b σ α L x₀) * ε⁻¹ ^ 2)
        ≤ Real.log γ₀⁻¹ * Real.sqrt (Real.sqrt (Upsilon2Sq b σ α L x₀) * ε⁻¹) →
      let R : ℕ := ⌈Real.logb 2 (Real.sqrt (Upsilon2Sq b σ α L x₀) / ε)⌉₊
      let T : ℕ → ℝ := fun r =>
        Upsilon2Sq b σ α L x₀ * Real.log γ₀⁻¹ / α * ε⁻¹ ^ 2 * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ))
      let τ : ℝ := α⁻¹ * |Real.log ε| + (2 * α)⁻¹ * Real.log (Real.sqrt (Upsilon2Sq b σ α L x₀))
      eLpNorm (fun ω => estimator b σ x₀ γ₀ R τ T B f ω - ∫ x, f x ∂π) 2 P
          ≤ ENNReal.ofReal (C₁ * MLLangevin.ConvexA1.lipConst f * ε) ∧
        cost R γ₀ T ≤ (1 / 2 + Real.sqrt 2) / (Real.sqrt 2 - 1)
          * (Upsilon2Sq b σ α L x₀ * Real.log γ₀⁻¹ / (γ₀ * α)) * ε⁻¹ ^ 2 := by
  refine ⟨9 + Real.sqrt 920 * serS + Real.sqrt 5 + 2 * Real.sqrt 5 + 192 * Real.sqrt 5, ?_⟩
  intro d Ω _ P _ B hB _hind b L α σ hlip hconv hα hαL hc2 hσ Xsol hXsol π hπ hinv f hfK hfi
    x₀ γ₀ ε hγ₀ hγ₀le hε hε1 hhyp R T τ
  haveI := hπ
  have hαL' : α ≤ L := le_trans hαL (min_le_left _ _)
  have hα1 : α ≤ 1 := le_trans hαL (min_le_right _ _)
  have hγa : γ₀ ≤ α / (2 * L ^ 2) := le_trans hγ₀le (min_le_left _ _)
  have hγ1 : γ₀ ≤ 1 / 2 := le_trans hγ₀le (min_le_right _ _)
  have H0 : LHyp b L α γ₀ := ⟨hlip, hconv, hα, hαL', hα1, hc2, hγ₀, hγa, hγ1⟩
  have hγl : γ₀ * (L ^ 2 / α) ≤ 1 / 2 := H0.hlam
  have hRdef : R = ⌈Real.logb 2 (Real.sqrt (Upsilon2Sq b σ α L x₀) / ε)⌉₊ := rfl
  have hτdef : τ = α⁻¹ * |Real.log ε| + (2 * α)⁻¹ * Real.log (Real.sqrt (Upsilon2Sq b σ α L x₀)) := rfl
  have hTdef : ∀ r : ℕ, T r = Upsilon2Sq b σ α L x₀ * Real.log γ₀⁻¹ / α * ε⁻¹ ^ 2
      * ((2 * Real.sqrt 2) ^ r)⁻¹ := fun r => by
    show _ * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)) = _
    rw [two_rpow_neg]
  clear_value R T τ
  set Y := Upsilon2Sq b σ α L x₀ with hYdef
  have hY1 : 1 ≤ Y := le_max_left _ _
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨hK0, -⟩ := lipConst_spec hfK
  set K : ℝ≥0 := ⟨MLLangevin.ConvexA1.lipConst f, hK0⟩ with hKdef
  have hf : LipschitzWith K f := lipConst_lip hfK
  have hKK : (K : ℝ) = MLLangevin.ConvexA1.lipConst f := rfl
  rw [← hKK]
  have hKn : (0 : ℝ) ≤ K := K.2
  set ℓ := Real.log γ₀⁻¹ with hℓdef
  have hℓ : 1 / 2 ≤ ℓ := by
    have h1 : Real.log γ₀ ≤ Real.log (1 / 2) := Real.log_le_log hγ₀ hγ1
    rw [one_div, Real.log_inv] at h1
    rw [hℓdef, Real.log_inv]
    have := Real.log_two_gt_d9
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  -- the number of levels
  have hsY : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
  have hy1 : 1 < Real.sqrt Y / ε := by rw [lt_div_iff₀ hε]; linarith
  obtain ⟨hR1, hRlt, hRge⟩ := R_facts hy1
  rw [← hRdef] at hR1 hRlt hRge
  obtain ⟨m, hm⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel] at hRlt
  rw [hm] at hRge
  -- the warm start
  obtain ⟨hτ0, hxτ, hlogτ⟩ := tau_facts hY1 hα hε hε1
  rw [← hτdef] at hτ0 hxτ hlogτ
  set x := Real.sqrt (Real.sqrt Y) / ε with hxdef
  have hxY : x ^ 2 * ε ^ 2 = Real.sqrt Y := by
    rw [hxdef, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; field_simp
  have hxε : 1 ≤ ε * x := by
    rw [hxdef, mul_div_cancel₀ _ hε.ne']; exact Real.one_le_sqrt.mpr hsY
  have hmx : (2 : ℝ) ^ m < x ^ 2 * ε := by
    have : x ^ 2 * ε = Real.sqrt Y / ε := by
      rw [eq_div_iff hε.ne', ← hxY]; ring
    rw [this]; exact hRlt
  -- the horizons
  set c := Y * ℓ / α * ε⁻¹ ^ 2 with hcdef
  have hc0 : 0 < c := by positivity
  have hcy : c = ℓ * (Real.sqrt Y / ε) ^ 2 / α := by
    rw [hcdef, div_pow, Real.sq_sqrt hY0]; field_simp
  have hτy : 2 * Real.sqrt 2 * (α * τ) ≤ ℓ * Real.sqrt (Real.sqrt Y / ε) := by
    rw [hlogτ] at hhyp
    rw [div_eq_mul_inv]
    linarith
  obtain ⟨hτR, h2τ⟩ := T_facts m hα hℓ0 hτ0 hRlt hcy hτy
  have hTc : ∀ r, T r = c / (2 * Real.sqrt 2) ^ r := fun r => by rw [hTdef, div_eq_mul_inv]
  have h2τ' : ∀ r ≤ m, 2 * τ ≤ T r := fun r hr => by rw [hTc]; exact h2τ r hr
  have hτR' : τ < T (1 + m) := by rw [hTc, add_comm]; exact hτR
  have hτlt : ∀ r ≤ m, τ < T r := fun r hr => by
    have h := h2τ' r hr
    have : 0 < T r := by rw [hTc]; positivity
    linarith
  have hτle : ∀ r ≤ R, τ ≤ T r := fun r hr => by
    rcases Nat.lt_or_ge r R with h | h
    · exact (hτlt r (by omega)).le
    · have : r = 1 + m := by omega
      rw [this]; exact hτR'.le
  have hτT0 : τ < T 0 := hτlt 0 (Nat.zero_le _)
  have hHj : ∀ j : ℕ, LHyp b L α (γ₀ / 2 ^ j) := fun j => H0.scale j
  constructor
  swap
  · have hTfun : T = fun r : ℕ => c * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)) :=
      funext fun r => by rw [hTdef, two_rpow_neg]
    rw [hTfun]
    refine (cost_geom_bound R γ₀ c hγ₀ hc0.le).trans (le_of_eq ?_)
    rw [hcdef]; ring
  set A0 : Ω → ℝ := fun ω => lev0Avg b σ f x₀ γ₀ τ (T 0) (incr (B 0) γ₀ ω) with hA0
  set A : ℕ → Ω → ℝ := fun j ω => levAvg b σ f x₀ (γ₀ / 2 ^ j) τ (T (1 + j))
    (incr (B (1 + j)) (γ₀ / 2 ^ j / 2) ω) with hA
  have hest : (fun ω => estimator b σ x₀ γ₀ R τ T B f ω - ∫ x, f x ∂π)
      = fun ω => A0 ω + (∑ j ∈ Finset.range m, A j ω + A m ω) - ∫ x, f x ∂π := by
    funext ω
    rw [estimator_eq x₀ hγ₀ R hτle hτT0 B ω, hm, Finset.sum_range_succ]
  rw [hest]
  set Ea : ℝ → ℝ := fun h => Real.exp ((α - h * L ^ 2 / 2) * h)
    * Real.exp (-((α - h * L ^ 2 / 2) * τ)) / (α - h * L ^ 2 / 2) with hEa
  have hEa0 : ∀ j : ℕ, 0 ≤ Ea (γ₀ / 2 ^ j) := fun j => by
    have := (hHj j).rate_pos
    simp only [hEa]; positivity
  set e0 := (T 0 - τ)⁻¹ * ((K : ℝ) * Real.sqrt (5 * Y) * Ea γ₀) with he0
  set E : ℕ → ℝ := fun j => (T (1 + j) - τ)⁻¹ * (2 * (K : ℝ) * Real.sqrt (5 * Y) * Ea (γ₀ / 2 ^ j))
    with hE
  set eB := (K : ℝ) * (2 * (γ₀ / 2 ^ m * ((L ^ 2 / α) * Real.sqrt (5 * Y)))) with heB
  have hβ : |∫ ω, A0 ω ∂P + ∑ j ∈ Finset.range m, ∫ ω, A j ω ∂P - ∫ x, f x ∂π|
      ≤ e0 + ∑ j ∈ Finset.range m, E j + eB := by
    refine bias_combine _ _ _ _ (fun j => ∫ ω, A j ω ∂P) (fun j => ellH b σ (γ₀ / 2 ^ j) f x₀) E m
      ?_ ?_ ?_
    · have h := mean_level0_dev (hB 0) H0 hσ hf x₀ hτ0 hτT0
      have e : γ₀ / 2 ^ 0 = γ₀ := by simp
      show |_ - ellH b σ (γ₀ / 2 ^ 0) f x₀| ≤ e0
      rw [e]; exact h
    · intro j hj
      have h := mean_level_dev (hB (1 + j)) (hHj j) hσ hf x₀ hτ0
        (hτlt (1 + j) (by have := Finset.mem_range.mp hj; omega))
      have e : γ₀ / 2 ^ (j + 1) = γ₀ / 2 ^ j / 2 := by rw [pow_succ, div_div]
      show |_ - (ellH b σ (γ₀ / 2 ^ (j + 1)) f x₀ - _)| ≤ E j
      rw [e]; exact h
    · exact ellH_sub_pi (hB 0) (hHj m) hσ x₀ hXsol hinv hf hfi
  refine (l2_assembly A0 (A m) A (Finset.range m) (∫ ω, A0 ω ∂P) (∫ x, f x ∂π)
    (fun j => ∫ ω, A j ω ∂P)
    (((measurable_lev0Avg (σ := σ) H0 hf x₀ τ (T 0)).comp
      (measurable_incr (hB 0) γ₀)).aestronglyMeasurable)
    (((measurable_levAvg (σ := σ) (hHj m) hf x₀ τ (T (1 + m))).comp
      (measurable_incr (hB (1 + m)) _)).aestronglyMeasurable)
    (fun j => ((measurable_levAvg (σ := σ) (hHj j) hf x₀ τ (T (1 + j))).comp
      (measurable_incr (hB (1 + j)) _)).aestronglyMeasurable)
    _ _ _ _
    (eLpNorm_lev0Avg (hB 0) H0 hσ hf x₀ hτ0 hτT0)
    (fun j hj => eLpNorm_levAvg (hB (1 + j)) (hHj j) hσ hf x₀ hτ0
      (hτlt (1 + j) (by have := Finset.mem_range.mp hj; omega)))
    (eLpNorm_levAvg_crude (hB (1 + m)) (hHj m) hσ hf x₀ hτ0 hτR')
    hβ (Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [← hYdef]
  have b0 : Real.sqrt (20 * (K : ℝ) ^ 2 * Y / (α * (T 0 - τ))) ≤ 9 * K * ε :=
    var0_term hY1 hα hℓ hε hKn hτ0 (by rw [hTc, pow_zero, div_one]) (h2τ' 0 (Nat.zero_le _))
  have bv : ∑ r ∈ Finset.range m, Real.sqrt (46 * (γ₀ / 2 ^ r) * (K : ℝ) ^ 2
      * (γ₀ / 2 ^ r * (L ^ 2 / α)) * Y * max (L ^ 2 / α) 1
      * (4 + 2 * Real.log (1 / (γ₀ / 2 ^ r))) / (α * (T (1 + r) - τ)))
      ≤ Real.sqrt 920 * K * ε * serS := by
    calc _ ≤ ∑ r ∈ Finset.range m, Real.sqrt 920 * K * ε
            * ((1 + (r : ℝ)) * Real.sqrt (Real.sqrt 2 / 2) ^ r) :=
          Finset.sum_le_sum fun j hj => varj_term j hY1 hα hℓ hℓdef hε hKn hτ0 hγ₀ hγ1 hγl
            (by rw [hTc, div_eq_mul_inv])
            (h2τ' (1 + j) (by have := Finset.mem_range.mp hj; omega))
      _ = Real.sqrt 920 * K * ε
            * ∑ r ∈ Finset.range m, (1 + (r : ℝ)) * Real.sqrt (Real.sqrt 2 / 2) ^ r := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt 920 * K * ε * serS :=
          mul_le_mul_of_nonneg_left (serS_bound m) (by positivity)
  have bR := varR_term m hγ₀ hα hY0 hγl hε hKn hRge
  have bB : eB ≤ 2 * Real.sqrt 5 * K * ε := bias_term m hγ₀ hα hγl hε hKn hRge
  set tt : ℕ → ℝ := fun r => 24 * Real.sqrt 5 * K / ℓ
    * ((2 * Real.sqrt 2) ^ r / x ^ 3 + Real.sqrt 2 ^ r / (2 * x ^ 2)) with htt
  have t0 : e0 ≤ tt 0 := by
    have h := trans_term (Y := Y) (L := L) (h := γ₀) (T' := T 0) 0 hY1 hα hα1 hℓ hε hτ0 hxτ hxY
      hKn hγ₀ hγ1 (by rw [pow_zero]; linarith) (by rw [hTc, div_eq_mul_inv]) (h2τ' 0 (Nat.zero_le _))
    refine le_trans ?_ h
    have hEg : 0 ≤ Ea γ₀ := by have := H0.rate_pos; simp only [hEa]; positivity
    have hT0 : 0 ≤ (T 0 - τ)⁻¹ := inv_nonneg.mpr (by linarith)
    have : (K : ℝ) * Real.sqrt (5 * Y) * Ea γ₀ ≤ 2 * K * Real.sqrt (5 * Y) * Ea γ₀ := by
      have : 0 ≤ (K : ℝ) * Real.sqrt (5 * Y) * Ea γ₀ := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left this hT0
  have tj : ∀ j ∈ Finset.range m, E j ≤ tt (1 + j) := fun j hj => by
    have hh1 : γ₀ / 2 ^ j ≤ 1 / 2 :=
      (div_le_self hγ₀.le (one_le_pow₀ (by norm_num))).trans hγ1
    have hlam : γ₀ / 2 ^ j * (L ^ 2 / α) ≤ (1 / 2) ^ (1 + j) := by
      have e : (1 / 2 : ℝ) ^ (1 + j) = (1 / 2) / 2 ^ j := by rw [pow_add, pow_one, one_div_pow]; ring
      rw [e, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hγl (by positivity)
    exact trans_term (Y := Y) (L := L) (h := γ₀ / 2 ^ j) (T' := T (1 + j)) (1 + j) hY1 hα hα1 hℓ hε
      hτ0 hxτ hxY hKn (by positivity) hh1 hlam (by rw [hTc, div_eq_mul_inv])
      (h2τ' (1 + j) (by have := Finset.mem_range.mp hj; omega))
  have tsum : e0 + ∑ j ∈ Finset.range m, E j ≤ 192 * Real.sqrt 5 * K * ε := by
    calc e0 + ∑ j ∈ Finset.range m, E j ≤ tt 0 + ∑ j ∈ Finset.range m, tt (1 + j) :=
          add_le_add t0 (Finset.sum_le_sum tj)
      _ = ∑ r ∈ Finset.range (m + 1), tt r := by
          rw [Finset.sum_range_succ', add_comm (tt 0)]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [add_comm]
      _ = 24 * Real.sqrt 5 * K / ℓ * ∑ r ∈ Finset.range (m + 1),
            ((2 * Real.sqrt 2) ^ r / x ^ 3 + Real.sqrt 2 ^ r / (2 * x ^ 2)) := by
          rw [Finset.mul_sum]
      _ ≤ 24 * Real.sqrt 5 * K / ℓ * (4 * ε) :=
          mul_le_mul_of_nonneg_left (trans_sum m hε hε1.le hxε hmx) (by positivity)
      _ ≤ 192 * Real.sqrt 5 * K * ε :=
          final_trans (Real.sqrt_nonneg 5) hKn hε.le hℓ
  linarith


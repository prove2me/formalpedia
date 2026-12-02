-- Prove2me | solution 1 for BayesOptStop.Scheme.claim_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:39:41.755639+00:00
-- url     : https://prove2.me/submissions/47d9641e-933d-4bb2-959f-5ecde6f6737b

import Mathlib
import Definitions.hex_78.hex_97.Def_BayesOptStop_Scheme_Martingale
import Definitions.hex_fc.hex_5a.Def_BayesOptStop_Scheme_Improvement
import Theorems.hex_49.hex_ea.Thm_BayesOptStop_Scheme_lemma_2
import Theorems.hex_5e.hex_bc.Thm_BayesOptStop_Scheme_claim_1
import Theorems.hex_ee.hex_40.Thm_BayesOptStop_Scheme_lemma_10

section
namespace BayesOptStop.Scheme.Instance

variable {K m n : ℕ} (I : Instance K m n)

lemma l2_agree_refl (t : ℕ) (ω : Fin n → Fin m) : I.Agree t ω ω := fun _ _ => rfl
lemma l2_agree_symm {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') : I.Agree t ω' ω :=
  fun s hs => (h s hs).symm
lemma l2_agree_trans {t : ℕ} {ω ω' ω'' : Fin n → Fin m} (h : I.Agree t ω ω') (h' : I.Agree t ω' ω'') :
    I.Agree t ω ω'' := fun s hs => (h s hs).trans (h' s hs)
lemma l2_agree_mono {t t' : ℕ} (h : t ≤ t') {ω ω' : Fin n → Fin m} (h' : I.Agree t' ω ω') :
    I.Agree t ω ω' := fun s hs => h' s (lt_of_lt_of_le hs h)

lemma l2_prob_nonneg (hI : I.Valid) (ω : Fin n → Fin m) : 0 ≤ I.prob ω := by
  obtain ⟨_, h2, _, h4, _⟩ := hI
  exact Finset.sum_nonneg fun h _ => mul_nonneg (h2 h) (h4 h ω)

open Classical in
lemma l2_cell_eq {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') :
    Finset.univ.filter (I.Agree t ω) = Finset.univ.filter (I.Agree t ω') := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => I.l2_agree_trans (I.l2_agree_symm h) hx, fun hx => I.l2_agree_trans h hx⟩

open Classical in
lemma l2_cylProb_eq {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') :
    I.cylProb t ω = I.cylProb t ω' := by
  unfold Instance.cylProb; rw [I.l2_cell_eq h]

open Classical in
lemma l2_condExp_measurable (f : (Fin n → Fin m) → ℝ) (t : ℕ) : I.Measurable_t t (I.condExp f t) := by
  intro ω ω' h
  unfold Instance.condExp
  rw [I.l2_cell_eq h, I.l2_cylProb_eq h]

open Classical in
lemma l2_prob_le_cylProb (hI : I.Valid) (t : ℕ) (ω : Fin n → Fin m) : I.prob ω ≤ I.cylProb t ω := by
  unfold Instance.cylProb
  exact Finset.single_le_sum (f := I.prob) (fun x _ => I.l2_prob_nonneg hI x)
    (by simp [I.l2_agree_refl])

open Classical in
lemma l2_tower (hI : I.Valid) (f : (Fin n → Fin m) → ℝ) (t : ℕ) (ω : Fin n → Fin m) :
    I.condExp (I.condExp f (t + 1)) t ω = I.condExp f t ω := by
  unfold Instance.condExp
  congr 1
  have step : ∀ a ∈ Finset.univ.filter (I.Agree t ω),
      I.prob a * ((∑ b ∈ Finset.univ.filter (I.Agree (t + 1) a), I.prob b * f b) /
        I.cylProb (t + 1) a) =
      ∑ b ∈ Finset.univ.filter (I.Agree (t + 1) a),
        I.prob a * (I.prob b * f b) / I.cylProb (t + 1) a := by
    intro a _
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  rw [Finset.sum_congr rfl step]
  rw [Finset.sum_comm' (t' := Finset.univ.filter (I.Agree t ω))
    (s' := fun b => Finset.univ.filter (I.Agree (t + 1) b))]
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hC : ∀ a ∈ Finset.univ.filter (I.Agree (t + 1) b),
        I.prob a * (I.prob b * f b) / I.cylProb (t + 1) a =
        I.prob a * (I.prob b * f b) / I.cylProb (t + 1) b := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [I.l2_cylProb_eq ha]
    rw [Finset.sum_congr rfl hC, ← Finset.sum_div, ← Finset.sum_mul]
    have : ∑ a ∈ Finset.univ.filter (I.Agree (t + 1) b), I.prob a = I.cylProb (t + 1) b := rfl
    rw [this]
    by_cases h0 : I.cylProb (t + 1) b = 0
    · have : I.prob b = 0 :=
        le_antisymm (h0 ▸ I.l2_prob_le_cylProb hI (t + 1) b) (I.l2_prob_nonneg hI b)
      simp [this]
    · field_simp
  · intro a b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨I.l2_agree_symm h2, I.l2_agree_trans h1 (I.l2_agree_mono (Nat.le_succ t) h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨I.l2_agree_trans h2 (I.l2_agree_mono (Nat.le_succ t) h1), I.l2_agree_symm h1⟩

lemma l2_fold_ge (f : Fin n → ℝ) (s : Fin n) : f s ≤ Finset.univ.fold max 0 f :=
  (Finset.le_fold_max _).2 (Or.inr ⟨s, Finset.mem_univ s, le_rfl⟩)

lemma l2_X_nonneg (hI : I.Valid) (s : Fin n) (ω : Fin n → Fin m) : 0 ≤ I.X s ω := hI.1 _

end BayesOptStop.Scheme.Instance

namespace BayesOptStop.Scheme

end BayesOptStop.Scheme
end

section
namespace BayesOptStop.Scheme.Instance

variable {K m n : ℕ} (I : Instance K m n)

lemma c4_X_congr {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') (s : Fin n)
    (hs : s.val < t) : I.X s ω = I.X s ω' := by
  unfold Instance.X; exact h s hs

lemma c4_pathMax_meas : I.Measurable_t n I.pathMax := by
  intro ω ω' h
  unfold Instance.pathMax
  congr 1
  funext s
  exact I.c4_X_congr h s s.2

lemma c4_Mseq_meas (α₀ : ℝ) (ℓ : ℕ) : I.Measurable_t n (I.Mseq α₀ ℓ) := by
  induction ℓ with
  | zero => exact I.c4_pathMax_meas
  | succ ℓ ih =>
    intro ω ω' h
    have h1 : ∀ ω, I.Mseq α₀ (ℓ + 1) ω =
        I.Mseq α₀ ℓ ω * max (I.ratioMax (I.doob (I.Mseq α₀ ℓ)) ω) (alphaSeq α₀ ℓ) := fun _ => rfl
    rw [h1, h1, ih ω ω' h]
    congr 2
    unfold Instance.ratioMax
    congr 1
    funext s
    rw [I.c4_X_congr h s s.2]
    have := I.l2_condExp_measurable (I.Mseq α₀ ℓ) (s.val + 1) ω ω'
      (I.l2_agree_mono (Nat.succ_le_of_lt s.2) h)
    unfold Instance.doob
    rw [this]

open Classical in
lemma c4_cert0 (hI : I.Valid) : I.IsDualCertificate I.pathMax := by
  refine ⟨I.c4_pathMax_meas, ⟨fun t _ _ => I.l2_condExp_measurable _ t,
    fun t _ _ ω _ => I.l2_tower hI _ t ω⟩, ?_⟩
  intro s ω hω
  have hC : 0 < I.cylProb (s.val + 1) ω := lt_of_lt_of_le hω (I.l2_prob_le_cylProb hI _ ω)
  show I.X s ω ≤ I.condExp I.pathMax (s.val + 1) ω
  unfold Instance.condExp
  rw [le_div_iff₀ hC]
  unfold Instance.cylProb
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω' h => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  have hX : I.X s ω = I.X s ω' := I.c4_X_congr h s (Nat.lt_succ_self _)
  have hpm : I.X s ω' ≤ I.pathMax ω' := Instance.l2_fold_ge (fun s : Fin n => I.X s ω') s
  rw [hX]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hpm (I.l2_prob_nonneg hI ω')

lemma c4_cert (hI : I.Valid) (hS : I.Standing) (α₀ : ℝ) (ℓ : ℕ) :
    I.IsDualCertificate (I.Mseq α₀ ℓ) := by
  induction ℓ with
  | zero => exact I.c4_cert0 hI
  | succ ℓ ih =>
    exact ⟨I.c4_Mseq_meas α₀ (ℓ + 1), lemma_2 I hI hS (I.Mseq α₀ ℓ) ih (alphaSeq α₀ ℓ)⟩

lemma c4_alpha (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (q : ℕ) : 0 < alphaSeq a q ∧ alphaSeq a q ≤ 1 := by
  induction q with
  | zero => exact ⟨h0, h1⟩
  | succ q ih =>
    obtain ⟨p0, p1⟩ := ih
    show 0 < 1 / (1 + Real.log (1 / alphaSeq a q)) ∧ 1 / (1 + Real.log (1 / alphaSeq a q)) ≤ 1
    have : 0 ≤ Real.log (1 / alphaSeq a q) := Real.log_nonneg (by rw [le_div_iff₀ p0]; linarith)
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

lemma c4_rho_le_one (hI : I.Valid) (hS : I.Standing) (α₀ : ℝ) (ℓ : ℕ) (ω : Fin n → Fin m)
    (hω : 0 < I.prob ω) : I.rhoSeq α₀ ℓ ω ≤ 1 := by
  unfold Instance.rhoSeq Instance.ratioMax
  rw [Finset.fold_max_le]
  refine ⟨zero_le_one, fun s _ => ?_⟩
  have h := (I.c4_cert hI hS α₀ ℓ).2.2 s ω hω
  have hx := I.l2_X_nonneg hI s ω
  change I.X s ω ≤ I.Zseq α₀ ℓ (s.val + 1) ω at h
  rcases (lt_or_eq_of_le (le_trans hx h)) with hz | hz
  · rw [div_le_one hz]; exact h
  · change I.X s ω / I.Zseq α₀ ℓ (s.val + 1) ω ≤ 1
    rw [← hz]; simp

lemma c4_W_le_one (hI : I.Valid) (hS : I.Standing) (α₀ : ℝ) (h0 : 0 < α₀) (h1 : α₀ ≤ 1) (j : ℕ)
    (ω : Fin n → Fin m) (hω : 0 < I.prob ω) : I.Wseq α₀ j ω ≤ 1 := by
  unfold Instance.Wseq
  refine Finset.prod_le_one (fun ℓ _ => le_trans (Instance.c4_alpha α₀ h0 h1 ℓ).1.le (le_max_left _ _))
    (fun ℓ _ => max_le (Instance.c4_alpha α₀ h0 h1 ℓ).2 (I.c4_rho_le_one hI hS α₀ ℓ ω hω))

lemma c4_G_le_W (α₀ : ℝ) (h0 : 0 < α₀) (h1 : α₀ ≤ 1) (j : ℕ) (ω : Fin n → Fin m) :
    Gprod α₀ j ≤ I.Wseq α₀ j ω := by
  unfold Instance.Wseq Gprod
  exact Finset.prod_le_prod (fun ℓ _ => (Instance.c4_alpha α₀ h0 h1 ℓ).1.le) (fun ℓ _ => le_max_left _ _)

end BayesOptStop.Scheme.Instance
end

section
open MeasureTheory

namespace BayesOptStop.Scheme.Dev.C4

variable {Ω : Type*} [MeasurableSpace Ω] {α : Type*} [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

lemma integral_comp (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → α) (hT : Measurable T)
    (f : α → ℝ) :
    ∫ x, f (T x) ∂P = ∑ a, P.real {x | T x = a} * f a := by
  have h1 : ∫ x, f (T x) ∂P = ∫ a, f a ∂(P.map T) := by
    rw [integral_map hT.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  rw [h1, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul]
  congr 1
  rw [Measure.real, Measure.real, Measure.map_apply hT (measurableSet_singleton a)]
  rfl

lemma sum_real (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → α) (hT : Measurable T) :
    ∑ a, P.real {x | T x = a} = 1 := by
  have := integral_comp P T hT (fun _ => 1)
  simpa using this.symm

lemma bad_prob (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → α) (hT : Measurable T)
    (B : Set Ω) (κ : ℝ)
    (h : ∀ a, P.real {x | T x = a ∧ x ∈ B} ≤ κ * P.real {x | T x = a}) : P.real B ≤ κ := by
  have hsub : B ⊆ ⋃ a, {x | T x = a ∧ x ∈ B} := by
    intro x hx; exact Set.mem_iUnion.2 ⟨T x, rfl, hx⟩
  calc P.real B ≤ P.real (⋃ a, {x | T x = a ∧ x ∈ B}) := measureReal_mono hsub
    _ ≤ ∑ a, P.real {x | T x = a ∧ x ∈ B} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ a, κ * P.real {x | T x = a} := Finset.sum_le_sum fun a _ => h a
    _ = κ := by rw [← Finset.mul_sum, sum_real P T hT, mul_one]

lemma compl_lb (P : Measure Ω) [IsProbabilityMeasure P] (U : Set Ω) :
    1 - P.real U ≤ P.real Uᶜ := by
  have h := measureReal_union_le (μ := P) U Uᶜ
  rw [Set.union_compl_self, probReal_univ] at h
  linarith

end BayesOptStop.Scheme.Dev.C4
end

section
open MeasureTheory ProbabilityTheory

namespace BayesOptStop.Scheme

theorem claim4_Zj_eq {K m n : ℕ} (I : Instance K m n) (hI : I.Valid) (hS : I.Standing) (α₀ : ℝ)
    (j t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n) (ω : Fin n → Fin m) :
    I.Zseq α₀ j t ω = I.Zseq α₀ 0 t ω * I.biasedExp t ω (I.Wseq α₀ j) := by
  have := claim_1 I hI hS α₀ j t ht1 htn ω
  rw [this.1, this.2]

theorem chk_claim_4 {K m n : ℕ} (I : Instance K m n) (hI : I.Valid) (hS : I.Standing)
    (α₀ : ℝ) (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) (j : ℕ) (hj : 1 ≤ j) (t : ℕ) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (ω : Fin n → Fin m) (hω : 0 < I.cylProb t ω)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) (S : Fin r → Ω → (Fin n → Fin m)) (What : Fin r → Ω → ℝ)
    (hSm : ∀ i, Measurable (S i)) (hWm : ∀ i, Measurable (What i)) (hind : iIndepFun S P)
    (hlaw : ∀ i ω', P.real {x | S i x = ω'} = I.biasedProb t ω ω')
    (η κ : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hest : ∀ i ω', P.real {x | S i x = ω' ∧
        ¬ ((1 - η) * I.Wseq α₀ j ω' ≤ What i x ∧ What i x ≤ (1 - η)⁻¹ * I.Wseq α₀ j ω')} ≤
      κ * P.real {x | S i x = ω'}) :
    1 - κ * r - 2 * Real.exp (-(η ^ 2 * r * Gprod α₀ j) / 3) ≤
      P.real {x | (1 - η) ^ 2 * I.Zseq α₀ j t ω ≤ I.Zseq α₀ 0 t ω * ((∑ i, What i x) / r) ∧
        I.Zseq α₀ 0 t ω * ((∑ i, What i x) / r) ≤ ((1 - η) ^ 2)⁻¹ * I.Zseq α₀ j t ω} := by
  classical
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    simp
    linarith [measureReal_nonneg (μ := P) (s := {x : Ω | (1 - η) ^ 2 * I.Zseq α₀ j t ω ≤ 0 ∧
      0 ≤ ((1 - η) ^ 2)⁻¹ * I.Zseq α₀ j t ω})]
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hZ0 : 0 < I.Zseq α₀ 0 t ω := hS t ht1 htn ω hω
  set Z0 := I.Zseq α₀ 0 t ω with hZ0def
  set W := I.Wseq α₀ j with hWdef
  set G := Gprod α₀ j with hG
  have hGpos : 0 < G := Finset.prod_pos fun q _ => (Instance.c4_alpha α₀ hα0 hα1 q).1
  have hGW : ∀ ω', G ≤ W ω' := fun ω' => I.c4_G_le_W α₀ hα0 hα1 j ω'
  -- biased probabilities
  have hbp_pos : ∀ ω', I.biasedProb t ω ω' ≠ 0 → 0 < I.prob ω' := by
    intro ω' h
    unfold Instance.biasedProb at h
    split_ifs at h with hag
    · rcases (I.l2_prob_nonneg hI ω').eq_or_lt with h0 | hp
      · rw [← h0] at h; simp at h
      · exact hp
    · exact absurd rfl h
  have hW1 : ∀ ω', I.biasedProb t ω ω' ≠ 0 → W ω' ≤ 1 := fun ω' h =>
    I.c4_W_le_one hI hS α₀ hα0 hα1 j ω' (hbp_pos ω' h)
  -- the clipped values
  set f : (Fin n → Fin m) → ℝ := fun ω' => min (W ω') 1 with hf
  have hfW : ∀ ω', I.biasedProb t ω ω' ≠ 0 → f ω' = W ω' := fun ω' h => min_eq_left (hW1 ω' h)
  have hf0 : ∀ ω', 0 ≤ f ω' := fun ω' => le_min (le_trans hGpos.le (hGW ω')) zero_le_one
  have hf1 : ∀ ω', f ω' ≤ 1 := fun ω' => min_le_right _ _
  set Y : Fin r → Ω → ℝ := fun i x => f (S i x) with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => (measurable_of_finite f).comp (hSm i)
  have hYind : iIndepFun Y P := hind.comp (fun _ => f) (fun _ => measurable_of_finite f)
  have hYr : ∀ i x, Y i x ∈ Set.Icc (0 : ℝ) 1 := fun i x => ⟨hf0 _, hf1 _⟩
  have hint : ∀ i, Integrable (Y i) P := fun i =>
    (integrable_const (1 : ℝ)).mono' (hYm i).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hf1 _)
  -- expectation of each Y i
  have hEY : ∀ i, ∫ x, Y i x ∂P = I.biasedExp t ω W := by
    intro i
    have := Dev.C4.integral_comp P (S i) (hSm i) f
    simp only [hY]
    rw [this]
    unfold Instance.biasedExp
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [hlaw i ω']
    by_cases h0 : I.biasedProb t ω ω' = 0
    · simp [h0]
    · rw [hfW ω' h0]
  set ν := I.biasedExp t ω W with hν
  have hμ : ∫ y, (∑ i, Y i y) / r ∂P = ν := by
    rw [integral_div, integral_finsetSum _ (fun i _ => hint i)]
    simp only [hEY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsum1 : ∑ ω', I.biasedProb t ω ω' = 1 := by
    have := Dev.C4.sum_real P (S ⟨0, hr⟩) (hSm _)
    simpa [hlaw] using this
  have hbp0 : ∀ ω', 0 ≤ I.biasedProb t ω ω' := fun ω' => by
    rw [← hlaw ⟨0, hr⟩ ω']; exact measureReal_nonneg
  have hνG : G ≤ ν := by
    calc G = ∑ ω', I.biasedProb t ω ω' * G := by rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ ω', I.biasedProb t ω ω' * W ω' :=
          Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hGW ω') (hbp0 ω')
      _ = ν := rfl
  have hZj : I.Zseq α₀ j t ω = Z0 * ν := claim4_Zj_eq I hI hS α₀ j t ht1 htn ω
  -- Chernoff
  have hch := lemma_10 P r Y hYm hYind hYr η hη0.le hη1.le
  rw [hμ] at hch
  set A : Set Ω := {x | η * ν < |(∑ i, Y i x) / r - ν|} with hA
  have hAb : P.real A ≤ 2 * Real.exp (-(η ^ 2 * r * G) / 3) := by
    refine le_trans hch ?_
    gcongr
  -- bad events
  set B : Fin r → Set Ω := fun i => {x | 1 < W (S i x) ∨
      ¬ ((1 - η) * W (S i x) ≤ What i x ∧ What i x ≤ (1 - η)⁻¹ * W (S i x))} with hB
  have hBb : ∀ i, P.real (B i) ≤ κ := by
    intro i
    refine Dev.C4.bad_prob P (S i) (hSm i) (B i) κ fun a => ?_
    by_cases h0 : I.biasedProb t ω a = 0
    · have hz : P.real {x | S i x = a} = 0 := by rw [hlaw i a, h0]
      have : P.real {x | S i x = a ∧ x ∈ B i} ≤ P.real {x | S i x = a} :=
        measureReal_mono (fun x hx => hx.1)
      rw [hz] at this ⊢
      simpa using this
    · have ha := hW1 a h0
      refine le_trans (measureReal_mono ?_) (hest i a)
      intro x ⟨hx1, hx2⟩
      refine ⟨hx1, ?_⟩
      simp only [hB, Set.mem_setOf_eq, hx1] at hx2
      rcases hx2 with h | h
      · exact absurd ha (not_le.2 h)
      · exact h
  set U : Set Ω := A ∪ ⋃ i, B i with hU
  have hUb : P.real U ≤ 2 * Real.exp (-(η ^ 2 * r * G) / 3) + κ * r := by
    calc P.real U ≤ P.real A + P.real (⋃ i, B i) := measureReal_union_le _ _
      _ ≤ P.real A + ∑ i, P.real (B i) := by gcongr; exact measureReal_iUnion_fintype_le _
      _ ≤ 2 * Real.exp (-(η ^ 2 * r * G) / 3) + κ * r := by
          have : ∑ i, P.real (B i) ≤ κ * r := by
            calc ∑ i, P.real (B i) ≤ ∑ _i : Fin r, κ := Finset.sum_le_sum fun i _ => hBb i
              _ = κ * r := by simp [mul_comm]
          linarith [hAb]
  have hsub : Uᶜ ⊆ {x | (1 - η) ^ 2 * I.Zseq α₀ j t ω ≤ Z0 * ((∑ i, What i x) / r) ∧
        Z0 * ((∑ i, What i x) / r) ≤ ((1 - η) ^ 2)⁻¹ * I.Zseq α₀ j t ω} := by
    intro x hx
    simp only [hU, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hx
    obtain ⟨hxA, hxB⟩ := hx
    have hd : 0 < 1 - η := by linarith
    have hWle : ∀ i, W (S i x) ≤ 1 := fun i => by
      have := hxB i
      simp only [hB, Set.mem_setOf_eq, not_or, not_lt] at this
      exact this.1
    have hWhat : ∀ i, (1 - η) * W (S i x) ≤ What i x ∧ What i x ≤ (1 - η)⁻¹ * W (S i x) := fun i => by
      have := hxB i
      simp only [hB, Set.mem_setOf_eq, not_or, not_not] at this
      exact this.2
    have hYW : ∑ i, Y i x = ∑ i, W (S i x) := Finset.sum_congr rfl fun i _ => min_eq_left (hWle i)
    have hxA' : |(∑ i, W (S i x)) / r - ν| ≤ η * ν := by
      have := hxA
      simp only [hA, Set.mem_setOf_eq, not_lt, hYW] at this
      exact this
    obtain ⟨hl, hu⟩ := abs_le.1 hxA'
    set wb := (∑ i, W (S i x)) / r with hwb
    have hsh1 : (1 - η) * wb ≤ (∑ i, What i x) / r := by
      rw [hwb, ← mul_div_assoc, div_le_div_iff_of_pos_right hrR, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hWhat i).1
    have hsh2 : (∑ i, What i x) / r ≤ (1 - η)⁻¹ * wb := by
      rw [hwb, ← mul_div_assoc, div_le_div_iff_of_pos_right hrR, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hWhat i).2
    have hdinv : 1 + η ≤ (1 - η)⁻¹ := by
      rw [← one_div, le_div_iff₀ hd]; nlinarith
    have hνpos : 0 < ν := lt_of_lt_of_le hGpos hνG
    rw [hZj]
    set sh := (∑ i, What i x) / r with hsh
    constructor
    · have h1 : (1 - η) * ν ≤ wb := by linarith
      have h : (1 - η) ^ 2 * ν ≤ sh := by
        calc (1 - η) ^ 2 * ν = (1 - η) * ((1 - η) * ν) := by ring
          _ ≤ (1 - η) * wb := mul_le_mul_of_nonneg_left h1 hd.le
          _ ≤ sh := hsh1
      calc (1 - η) ^ 2 * (Z0 * ν) = Z0 * ((1 - η) ^ 2 * ν) := by ring
        _ ≤ Z0 * sh := mul_le_mul_of_nonneg_left h hZ0.le
    · have h2 : sh ≤ ((1 - η) ^ 2)⁻¹ * ν := by
        have h3 : wb ≤ (1 + η) * ν := by linarith
        calc sh ≤ (1 - η)⁻¹ * wb := hsh2
          _ ≤ (1 - η)⁻¹ * ((1 + η) * ν) :=
              mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hd.le)
          _ ≤ (1 - η)⁻¹ * ((1 - η)⁻¹ * ν) := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hd.le)
              exact mul_le_mul_of_nonneg_right hdinv hνpos.le
          _ = ((1 - η) ^ 2)⁻¹ * ν := by rw [sq, mul_inv, mul_assoc]
      calc Z0 * sh ≤ Z0 * (((1 - η) ^ 2)⁻¹ * ν) := mul_le_mul_of_nonneg_left h2 hZ0.le
        _ = ((1 - η) ^ 2)⁻¹ * (Z0 * ν) := by ring
  calc 1 - κ * r - 2 * Real.exp (-(η ^ 2 * r * G) / 3) ≤ 1 - P.real U := by linarith
    _ ≤ P.real Uᶜ := Dev.C4.compl_lb P U
    _ ≤ _ := measureReal_mono hsub

end BayesOptStop.Scheme
end

theorem solution : type_of% @BayesOptStop.Scheme.chk_claim_4 := @BayesOptStop.Scheme.chk_claim_4

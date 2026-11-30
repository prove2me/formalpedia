-- Prove2me | solution 1 for IncoherentPurity.Adaptive.haar_averages
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:42:54.051962+00:00
-- url     : https://prove2.me/submissions/0fd8cf1f-ed1d-461e-97b7-b023719916a6

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments
import Theorems.hex_5e.hex_81.Thm_IncoherentPurity_Adaptive_collision_statistics

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

variable {d : ℕ}

def aux_ha_col (hd : 0 < d) (U : Unitary d) : Fin d → ℂ := fun i => U.val i ⟨0, hd⟩

lemma aux_ha_col_cont (hd : 0 < d) : Continuous (aux_ha_col hd) :=
  continuous_pi fun i => continuous_subtype_val.matrix_elem i _

lemma aux_ha_pureHaar (hd : 0 < d) (H : HaarBasis d) :
    pureHaar H = H.law.map (aux_ha_col hd) := by
  simp [pureHaar, hd]; rfl

lemma aux_ha_prob (hd : 0 < d) (H : HaarBasis d) : IsProbabilityMeasure (pureHaar H) := by
  have := H.probability
  rw [aux_ha_pureHaar hd H]
  exact Measure.isProbabilityMeasure_map (aux_ha_col_cont hd).measurable.aemeasurable

lemma aux_ha_integrable (hd : 0 < d) (H : HaarBasis d) {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (F : (Fin d → ℂ) → E) (hF : Continuous F) : Integrable F (pureHaar H) := by
  have := H.probability
  rw [aux_ha_pureHaar hd H,
    integrable_map_measure hF.aestronglyMeasurable (aux_ha_col_cont hd).measurable.aemeasurable]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℂ) 1).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.of_bound ((hF.comp (aux_ha_col_cont hd)).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun U => ?_)
  apply hC
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => entry_norm_bound_of_unitary U.2 _ _

/-- Haar moments in matching form (from the platform theorem `haar_moments`). -/
lemma aux_ha_mom (hd : 0 < d) (H : HaarBasis d) {r : ℕ} (X Y : Fin r → Fin d) :
    ∫ v, ∏ k, (v (X k) * star (v (Y k))) ∂pureHaar H =
      (∑ π : Equiv.Perm (Fin r), if X ∘ π = Y then (1 : ℂ) else 0) /
        ∏ j : Fin r, ((d : ℂ) + j) := by
  classical
  have h := congrFun (congrFun (haar_moments hd H r).2 X) Y
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul] at h
  have e : ∫ v, ∏ k, (v (X k) * star (v (Y k))) ∂pureHaar H =
      ∫ v, tensorPower (outer v) r X Y ∂pureHaar H := rfl
  rw [e, h]
  have hs : ∀ π : Equiv.Perm (Fin r), permutationOp d r π X Y = if X ∘ π = Y then 1 else 0 := by
    intro π
    unfold permutationOp
    have hiff : X = Y ∘ π.symm ↔ X ∘ π = Y := by
      constructor
      · rintro rfl; funext k; simp
      · rintro rfl; funext k; simp
    by_cases h1 : X ∘ π = Y
    · rw [if_pos (hiff.mpr h1), if_pos h1]
    · rw [if_neg (fun h' => h1 (hiff.mp h')), if_neg h1]
  simp only [hs]
  push_cast
  ring

lemma aux_ha_mom1 (hd : 0 < d) (H : HaarBasis d) (x y : Fin d) :
    ∫ v, v x * star (v y) ∂pureHaar H = (if x = y then (1 : ℂ) else 0) / d := by
  have := aux_ha_mom hd H (r := 1) ![x] ![y]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at this
  rw [this, Fintype.sum_unique]
  congr 1
  · simp [funext_iff]
  · simp

lemma aux_ha_mom2 (hd : 0 < d) (H : HaarBasis d) (x0 x1 y0 y1 : Fin d) :
    ∫ v, v x0 * star (v y0) * (v x1 * star (v y1)) ∂pureHaar H =
      ((if x0 = y0 ∧ x1 = y1 then (1 : ℂ) else 0) + (if x1 = y0 ∧ x0 = y1 then (1 : ℂ) else 0)) /
        ((d : ℂ) * (d + 1)) := by
  have := aux_ha_mom hd H (r := 2) ![x0, x1] ![y0, y1]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]
  congr 1
  · simp [funext_iff, Fin.forall_fin_succ]
  · simp

lemma aux_ha_mom3 (hd : 0 < d) (H : HaarBasis d) (x0 x1 x2 y0 y1 y2 : Fin d) :
    ∫ v, v x0 * star (v y0) * (v x1 * star (v y1)) * (v x2 * star (v y2)) ∂pureHaar H =
      ((if x0 = y0 ∧ x1 = y1 ∧ x2 = y2 then (1 : ℂ) else 0) +
       (if x1 = y0 ∧ x0 = y1 ∧ x2 = y2 then (1 : ℂ) else 0) +
       (if x2 = y0 ∧ x1 = y1 ∧ x0 = y2 then (1 : ℂ) else 0) +
       (if x0 = y0 ∧ x2 = y1 ∧ x1 = y2 then (1 : ℂ) else 0) +
       (if x1 = y0 ∧ x2 = y1 ∧ x0 = y2 then (1 : ℂ) else 0) +
       (if x2 = y0 ∧ x0 = y1 ∧ x1 = y2 then (1 : ℂ) else 0)) /
        ((d : ℂ) * (d + 1) * (d + 2)) := by
  have := aux_ha_mom hd H (r := 3) ![x0, x1, x2] ![y0, y1, y2]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
  rw [this]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  congr 1
  · simp [funext_iff, Fin.forall_fin_succ, Equiv.swap_apply_of_ne_of_ne]; ring
  · simp

lemma aux_ha_exists_unitary (hd : 0 < d) (u : Fin d → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) :
    ∃ W : Unitary d, ∀ i, W.val i ⟨0, hd⟩ = u i := by
  classical
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 u
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [x, hu]
  have hon : Orthonormal ℂ (({⟨0, hd⟩} : Set (Fin d)).domRestrict (fun _ => x)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp only [inner_self_eq_norm_sq_to_K, if_true]
    change ((‖x‖ : ℝ) : ℂ) ^ 2 = 1
    rw [hx]; norm_num
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨(EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  intro i
  have := hb ⟨0, hd⟩ rfl
  simp [Module.Basis.toMatrix_apply, this, x]

def aux_ha_shift (H : HaarBasis d) (W : Unitary d) : HaarBasis d where
  law := H.law.map (fun U => U * W)
  probability := by
    have := H.probability
    exact Measure.isProbabilityMeasure_map (continuous_id.mul continuous_const).measurable.aemeasurable
  invariant := by
    intro U
    have m1 : Measurable (fun V : Unitary d => V * W) := (continuous_id.mul continuous_const).measurable
    have m2 : Measurable (fun V : Unitary d => U * V) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map m2 m1]
    have : (fun V : Unitary d => U * V) ∘ (fun V => V * W) = (fun V => V * W) ∘ (fun V => U * V) :=
      funext fun V => (mul_assoc U V W).symm
    rw [this, ← Measure.map_map m1 m2, H.invariant U]

lemma aux_ha_col_law (hd : 0 < d) (H : HaarBasis d) (i : Fin d) :
    ∃ H' : HaarBasis d, ∀ F : (Fin d → ℂ) → ℂ, Continuous F →
      ∫ U, F (fun c => U.val c i) ∂H.law = ∫ v, F v ∂pureHaar H' := by
  classical
  obtain ⟨W, hW⟩ := aux_ha_exists_unitary hd (Pi.single i 1) (by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp)
  refine ⟨aux_ha_shift H W, fun F hF => ?_⟩
  rw [aux_ha_pureHaar hd, integral_map (aux_ha_col_cont hd).measurable.aemeasurable
    hF.aestronglyMeasurable]
  change _ = ∫ U, F (aux_ha_col hd U) ∂(H.law.map (fun U => U * W))
  have hm : Measurable (fun V : Unitary d => V * W) :=
    (continuous_id.mul continuous_const).measurable
  rw [integral_map (f := fun U : Unitary d => F (aux_ha_col hd U)) hm.aemeasurable
    (hF.comp (aux_ha_col_cont hd)).aestronglyMeasurable]
  congr 1; funext U
  congr 1; funext c
  show U.val c i = (U.val * W.val) c ⟨0, hd⟩
  rw [Matrix.mul_apply]
  simp [hW, Pi.single_apply]

def aux_ha_qf (ρ : Op d) (v : Fin d → ℂ) : ℂ := ∑ a, ∑ b, ρ a b * (v b * star (v a))

lemma aux_ha_int_sum (hd : 0 < d) (H : HaarBasis d) (F : Fin d → (Fin d → ℂ) → ℂ)
    (hF : ∀ a, Continuous (F a)) :
    ∫ v, ∑ a, F a v ∂pureHaar H = ∑ a, ∫ v, F a v ∂pureHaar H :=
  integral_finsetSum _ (fun a _ => aux_ha_integrable hd H _ (hF a))

section collapse
variable (ρ : Op d) (htr : ∑ a, ρ a a = 1)
include htr

lemma aux_ha_P2a : ∑ a, ∑ b, ∑ a', ∑ b', ρ a b * ρ a' b' *
    (if b = a ∧ b' = a' then (1 : ℂ) else 0) = 1 := by
  simp [ite_and, Finset.sum_ite_eq', ← Finset.mul_sum, ← Finset.sum_mul, htr]

omit htr in
lemma aux_ha_P2b : ∑ a, ∑ b, ∑ a', ∑ b', ρ a b * ρ a' b' *
    (if b' = a ∧ b = a' then (1 : ℂ) else 0) = ∑ a, ∑ b, ρ a b * ρ b a := by
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma aux_ha_P31 : ∑ a, ∑ b, ∑ a', ∑ b', ∑ a'', ∑ b'', ρ a b * ρ a' b' * ρ a'' b'' *
    (if b = a ∧ b' = a' ∧ b'' = a'' then (1 : ℂ) else 0) = 1 := by
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', ← Finset.mul_sum, ← Finset.sum_mul, htr]

lemma aux_ha_P32 : ∑ a, ∑ b, ∑ a', ∑ b', ∑ a'', ∑ b'', ρ a b * ρ a' b' * ρ a'' b'' *
    (if b' = a ∧ b = a' ∧ b'' = a'' then (1 : ℂ) else 0) = ∑ a, ∑ b, ρ a b * ρ b a := by
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', ← Finset.mul_sum, htr]

lemma aux_ha_P33 : ∑ a, ∑ b, ∑ a', ∑ b', ∑ a'', ∑ b'', ρ a b * ρ a' b' * ρ a'' b'' *
    (if b'' = a ∧ b' = a' ∧ b = a'' then (1 : ℂ) else 0) = ∑ a, ∑ b, ρ a b * ρ b a := by
  simp only [ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, htr, mul_one]

lemma aux_ha_P34 : ∑ a, ∑ b, ∑ a', ∑ b', ∑ a'', ∑ b'', ρ a b * ρ a' b' * ρ a'' b'' *
    (if b = a ∧ b'' = a' ∧ b' = a'' then (1 : ℂ) else 0) = ∑ a, ∑ b, ρ a b * ρ b a := by
  simp only [ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, htr, one_mul]

omit htr in
lemma aux_ha_P35 : ∑ a, ∑ b, ∑ a', ∑ b', ∑ a'', ∑ b'', ρ a b * ρ a' b' * ρ a'' b'' *
    (if b' = a ∧ b'' = a' ∧ b = a'' then (1 : ℂ) else 0) = ∑ a, ∑ b, ∑ c, ρ a b * ρ b c * ρ c a := by
  simp only [ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  ring

omit htr in
lemma aux_ha_P36 : ∑ a, ∑ b, ∑ a', ∑ b', ∑ a'', ∑ b'', ρ a b * ρ a' b' * ρ a'' b'' *
    (if b'' = a ∧ b = a' ∧ b' = a'' then (1 : ℂ) else 0) = ∑ a, ∑ b, ∑ c, ρ a b * ρ b c * ρ c a := by
  simp only [ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

end collapse

lemma aux_ha_int_sum4 (hd : 0 < d) (H : HaarBasis d)
    (F : Fin d → Fin d → Fin d → Fin d → (Fin d → ℂ) → ℂ)
    (hF : ∀ a b c e, Continuous (F a b c e)) :
    ∫ v, ∑ a, ∑ b, ∑ c, ∑ e, F a b c e v ∂pureHaar H =
      ∑ a, ∑ b, ∑ c, ∑ e, ∫ v, F a b c e v ∂pureHaar H := by
  rw [aux_ha_int_sum hd H _ (fun a => continuous_finsetSum _ fun b _ =>
    continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun e _ => hF a b c e)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aux_ha_int_sum hd H _ (fun b => continuous_finsetSum _ fun c _ =>
    continuous_finsetSum _ fun e _ => hF a b c e)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [aux_ha_int_sum hd H _ (fun c => continuous_finsetSum _ fun e _ => hF a b c e)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [aux_ha_int_sum hd H _ (fun e => hF a b c e)]

lemma aux_ha_int_sum6 (hd : 0 < d) (H : HaarBasis d)
    (F : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → (Fin d → ℂ) → ℂ)
    (hF : ∀ a b c e f g, Continuous (F a b c e f g)) :
    ∫ v, ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, ∑ g, F a b c e f g v ∂pureHaar H =
      ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, ∑ g, ∫ v, F a b c e f g v ∂pureHaar H := by
  rw [aux_ha_int_sum4 hd H _ (fun a b c e => continuous_finsetSum _ fun f _ =>
    continuous_finsetSum _ fun g _ => hF a b c e f g)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  rw [aux_ha_int_sum hd H _ (fun f => continuous_finsetSum _ fun g _ => hF a b c e f g)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [aux_ha_int_sum hd H _ (fun g => hF a b c e f g)]

lemma aux_ha_E2 (hd : 0 < d) (H : HaarBasis d) (ρ : Op d) (htr : ∑ a, ρ a a = 1) :
    ∫ v, (aux_ha_qf ρ v) ^ 2 ∂pureHaar H =
      (1 + ∑ a, ∑ b, ρ a b * ρ b a) / ((d : ℂ) * (d + 1)) := by
  have hexp : ∀ v : Fin d → ℂ, (aux_ha_qf ρ v) ^ 2 = ∑ a, ∑ b, ∑ a', ∑ b',
      ρ a b * ρ a' b' * (v b * star (v a) * (v b' * star (v a'))) := by
    intro v
    rw [sq]; unfold aux_ha_qf
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  simp_rw [hexp]
  rw [aux_ha_int_sum4 hd H _ (fun a b a' b' => by fun_prop)]
  have step : ∀ a b a' b', ∫ v, ρ a b * ρ a' b' * (v b * star (v a) * (v b' * star (v a')))
      ∂pureHaar H = ρ a b * ρ a' b' * (if b = a ∧ b' = a' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1)) + ρ a b * ρ a' b' * (if b' = a ∧ b = a' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1)) := by
    intro a b a' b'
    rw [integral_const_mul, aux_ha_mom2 hd H]; ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => step a b a' b']
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [aux_ha_P2a ρ htr, aux_ha_P2b]
  ring

lemma aux_ha_E3 (hd : 0 < d) (H : HaarBasis d) (ρ : Op d) (htr : ∑ a, ρ a a = 1) :
    ∫ v, (aux_ha_qf ρ v) ^ 3 ∂pureHaar H =
      (1 + 3 * ∑ a, ∑ b, ρ a b * ρ b a + 2 * ∑ a, ∑ b, ∑ c, ρ a b * ρ b c * ρ c a) /
        ((d : ℂ) * (d + 1) * (d + 2)) := by
  have hexp : ∀ v : Fin d → ℂ, (aux_ha_qf ρ v) ^ 3 = ∑ a, ∑ b, ∑ a', ∑ b', ∑ a'', ∑ b'',
      ρ a b * ρ a' b' * ρ a'' b'' *
        (v b * star (v a) * (v b' * star (v a')) * (v b'' * star (v a''))) := by
    intro v
    rw [pow_three]; unfold aux_ha_qf
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b'' _ => ?_
    ring
  simp_rw [hexp]
  rw [aux_ha_int_sum6 hd H _ (fun a b a' b' a'' b'' => by fun_prop)]
  have step : ∀ a b a' b' a'' b'', ∫ v, ρ a b * ρ a' b' * ρ a'' b'' *
      (v b * star (v a) * (v b' * star (v a')) * (v b'' * star (v a''))) ∂pureHaar H =
      ρ a b * ρ a' b' * ρ a'' b'' * (if b = a ∧ b' = a' ∧ b'' = a'' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1) * (d + 2)) +
      ρ a b * ρ a' b' * ρ a'' b'' * (if b' = a ∧ b = a' ∧ b'' = a'' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1) * (d + 2)) +
      ρ a b * ρ a' b' * ρ a'' b'' * (if b'' = a ∧ b' = a' ∧ b = a'' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1) * (d + 2)) +
      ρ a b * ρ a' b' * ρ a'' b'' * (if b = a ∧ b'' = a' ∧ b' = a'' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1) * (d + 2)) +
      ρ a b * ρ a' b' * ρ a'' b'' * (if b' = a ∧ b'' = a' ∧ b = a'' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1) * (d + 2)) +
      ρ a b * ρ a' b' * ρ a'' b'' * (if b'' = a ∧ b = a' ∧ b' = a'' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1) * (d + 2)) := by
    intro a b a' b' a'' b''
    rw [integral_const_mul, aux_ha_mom3 hd H]; ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b'' _ => step a b a' b' a'' b'']
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [aux_ha_P31 ρ htr, aux_ha_P32 ρ htr, aux_ha_P33 ρ htr, aux_ha_P34 ρ htr, aux_ha_P35,
    aux_ha_P36]
  ring

lemma aux_ha_integrable_law (H : HaarBasis d) (F : (Fin d → ℂ) → ℂ) (hF : Continuous F)
    (i : Fin d) : Integrable (fun U : Unitary d => F (fun c => U.val c i)) H.law := by
  have := H.probability
  have hc : Continuous (fun U : Unitary d => fun c => U.val c i) :=
    continuous_pi fun c => continuous_subtype_val.matrix_elem c i
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℂ) 1).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.of_bound ((hF.comp hc).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun U => ?_)
  apply hC
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun c => entry_norm_bound_of_unitary U.2 _ _

lemma aux_ha_basis_eq (ρ : State d) (U : Unitary d) (i : Fin d) :
    ((basisProb ρ.val U i : ℝ) : ℂ) = aux_ha_qf ρ.val (fun c => U.val c i) := by
  have hpsd : (star U.val * ρ.val * U.val).PosSemidef := by
    have := ρ.2.1.conjTranspose_mul_mul_same U.val
    simpa [Matrix.star_eq_conjTranspose] using this
  have him := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).2
  have e : (star U.val * ρ.val * U.val) i i = aux_ha_qf ρ.val (fun c => U.val c i) := by
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul, aux_ha_qf]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [← e]
  apply Complex.ext
  · simp [basisProb]
  · simp [him]

lemma aux_ha_tr_real (ρ : State d) (k : ℕ) :
    (((ρ.val ^ k).trace.re : ℝ) : ℂ) = (ρ.val ^ k).trace := by
  have hH : (ρ.val ^ k).IsHermitian := ρ.2.1.isHermitian.pow k
  have h1 : star (ρ.val ^ k).trace = (ρ.val ^ k).trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  have him : (ρ.val ^ k).trace.im = 0 := Complex.conj_eq_iff_im.mp h1
  apply Complex.ext <;> simp [him]

lemma aux_ha_qf_cont (ρ : Op d) (k : ℕ) : Continuous (fun v : Fin d → ℂ => (aux_ha_qf ρ v) ^ k) := by
  unfold aux_ha_qf; fun_prop

lemma aux_ha_mu (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (k : ℕ) (E : ℂ)
    (hE : ∀ H' : HaarBasis d, ∫ v, (aux_ha_qf ρ.val v) ^ k ∂pureHaar H' = E) :
    ((mu H ρ.val k : ℝ) : ℂ) = (d : ℂ) * E := by
  unfold mu Q
  rw [← integral_complex_ofReal]
  push_cast
  simp_rw [aux_ha_basis_eq]
  rw [integral_finsetSum _ (fun i _ => aux_ha_integrable_law H _ (aux_ha_qf_cont ρ.val k) i)]
  have : ∀ i, ∫ U, (aux_ha_qf ρ.val (fun c => U.val c i)) ^ k ∂H.law = E := by
    intro i
    obtain ⟨H', hH'⟩ := aux_ha_col_law hd H i
    rw [hH' _ (aux_ha_qf_cont ρ.val k)]
    exact hE H'
  simp [this]

theorem aux_hb_q_nonneg {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    0 ≤ basisProb ρ.val U i := by
  have h : (star U.val * ρ.val * U.val).PosSemidef := by
    have := ρ.2.1.conjTranspose_mul_mul_same U.val
    simpa [Matrix.star_eq_conjTranspose] using this
  have := h.diag_nonneg (i := i)
  unfold basisProb
  exact (Complex.nonneg_iff.mp this).1

theorem aux_hb_q_sum {d : ℕ} (ρ : State d) (U : Unitary d) :
    ∑ i, basisProb ρ.val U i = 1 := by
  unfold basisProb
  have h1 : (star U.val * ρ.val * U.val).trace = 1 := by
    have : U.val * star U.val = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, this, Matrix.one_mul]
    exact ρ.2.2
  have := congrArg Complex.re h1
  simpa [Matrix.trace, Complex.re_sum] using this


theorem aux_hb_basisLaw_singleton {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    basisLaw ρ.val U {i} = ENNReal.ofReal (basisProb ρ.val U i) := by
  classical
  simp [basisLaw, Finset.sum_apply, Measure.dirac_apply', Set.indicator]

theorem aux_hb_basisLaw_prob {d : ℕ} (ρ : State d) (U : Unitary d) :
    IsProbabilityMeasure (basisLaw ρ.val U) := by
  constructor
  rw [← Set.iUnion_of_singleton (α := Fin d) , measure_iUnion]
  · simp only [aux_hb_basisLaw_singleton, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => aux_hb_q_nonneg ρ U i), aux_hb_q_sum]
    simp
  · intro i j hij; simpa using hij
  · intro i; exact MeasurableSet.singleton i

theorem aux_hb_fixed_prob {d s : ℕ} (ρ : State d) (U : Unitary d) :
    IsProbabilityMeasure (fixedLaw ρ.val U s) := by
  have := aux_hb_basisLaw_prob ρ U
  unfold fixedLaw; infer_instance

theorem aux_hb_integral {d s : ℕ} (ρ : State d) (U : Unitary d) (f : (Fin s → Fin d) → ℝ) :
    ∫ a, f a ∂fixedLaw ρ.val U s = ∑ a, (∏ t, basisProb ρ.val U (a t)) * f a := by
  have := aux_hb_fixed_prob (s := s) ρ U
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul]
  congr 1
  have := aux_hb_basisLaw_prob ρ U
  rw [measureReal_def, fixedLaw, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [aux_hb_basisLaw_singleton, ENNReal.toReal_ofReal (aux_hb_q_nonneg ρ U _)]

theorem aux_hb_q_le_one {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    basisProb ρ.val U i ≤ 1 := by
  rw [← aux_hb_q_sum ρ U]
  exact Finset.single_le_sum (fun j _ => aux_hb_q_nonneg ρ U j) (Finset.mem_univ i)

theorem aux_hb_w_meas {d s : ℕ} (ρ : Op d) (a : Fin s → Fin d) :
    Measurable (fun U : Unitary d => ∏ t, basisProb ρ U (a t)) := by
  have : Continuous (fun U : Unitary d => ∏ t, basisProb ρ U (a t)) := by
    unfold basisProb; fun_prop
  exact this.measurable

theorem aux_hb_w_nonneg {d s : ℕ} (ρ : State d) (U : Unitary d) (a : Fin s → Fin d) :
    0 ≤ ∏ t, basisProb ρ.val U (a t) :=
  Finset.prod_nonneg fun _ _ => aux_hb_q_nonneg ρ U _

theorem aux_hb_w_le {d s : ℕ} (ρ : State d) (U : Unitary d) (a : Fin s → Fin d) :
    ∏ t, basisProb ρ.val U (a t) ≤ 1 :=
  Finset.prod_le_one (fun _ _ => aux_hb_q_nonneg ρ U _) (fun _ _ => aux_hb_q_le_one ρ U _)

theorem aux_hb_fixed_singleton {d s : ℕ} (ρ : State d) (U : Unitary d) (a : Fin s → Fin d) :
    fixedLaw ρ.val U s {a} = ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) := by
  have := aux_hb_basisLaw_prob ρ U
  rw [fixedLaw, ← Set.univ_pi_singleton, Measure.pi_pi,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => aux_hb_q_nonneg ρ U _)]
  exact Finset.prod_congr rfl fun t _ => aux_hb_basisLaw_singleton ρ U _

theorem aux_hb_kernel_apply {d s : ℕ} (ρ : State d) (U : Unitary d)
    (S : Set (Unitary d × (Fin s → Fin d))) (hS : MeasurableSet S) :
    (fixedLaw ρ.val U s).map (fun a => (U,a)) S =
      ∑ a, ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) * S.indicator 1 (U,a) := by
  rw [Measure.map_apply measurable_prodMk_left hS]
  conv_lhs => rw [← Measure.sum_smul_dirac (fixedLaw ρ.val U s)]
  rw [Measure.sum_apply _ (measurable_prodMk_left hS), tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, aux_hb_fixed_singleton,
    Measure.dirac_apply' _ (measurable_prodMk_left hS)]
  congr 1

theorem aux_hb_kernel_meas {d s : ℕ} (ρ : State d) :
    Measurable (fun U : Unitary d => (fixedLaw ρ.val U s).map (fun a => (U,a))) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp_rw [aux_hb_kernel_apply ρ _ S hS]
  refine Finset.measurable_sum _ fun a _ => ?_
  refine (ENNReal.measurable_ofReal.comp (aux_hb_w_meas ρ.val a)).mul ?_
  exact (measurable_const.indicator hS).comp measurable_prodMk_right

theorem aux_hb_block_prob {d s : ℕ} (H : HaarBasis d) (ρ : State d) :
    IsProbabilityMeasure (blockLaw H ρ.val s) := by
  have := H.probability
  constructor
  rw [blockLaw, Measure.bind_apply MeasurableSet.univ (aux_hb_kernel_meas ρ).aemeasurable]
  have : ∀ U : Unitary d, (fixedLaw ρ.val U s).map (fun a => (U,a)) Set.univ = 1 := by
    intro U
    have := aux_hb_fixed_prob (s := s) ρ U
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
    simp
  simp [this]

theorem aux_hb_block_snd {d s : ℕ} (H : HaarBasis d) (ρ : State d) (a : Fin s → Fin d) :
    (blockLaw H ρ.val s).real (Prod.snd ⁻¹' {a}) =
      ∫ U, ∏ t, basisProb ρ.val U (a t) ∂H.law := by
  have := H.probability
  have hS : MeasurableSet (Prod.snd ⁻¹' {a} : Set (Unitary d × (Fin s → Fin d))) :=
    measurable_snd (measurableSet_singleton a)
  rw [measureReal_def, blockLaw, Measure.bind_apply hS (aux_hb_kernel_meas ρ).aemeasurable]
  have : ∀ U : Unitary d, (fixedLaw ρ.val U s).map (fun a => (U,a)) (Prod.snd ⁻¹' {a}) =
      ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) := by
    intro U
    rw [Measure.map_apply measurable_prodMk_left hS, ← aux_hb_fixed_singleton]
    rfl
  simp_rw [this]
  have hint : Integrable (fun U => ∏ t, basisProb ρ.val U (a t)) H.law := by
    refine Integrable.of_bound (aux_hb_w_meas ρ.val a).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (aux_hb_w_nonneg ρ U a)]
    exact aux_hb_w_le ρ U a
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun U => aux_hb_w_nonneg ρ U a),
    ENNReal.toReal_ofReal (integral_nonneg fun U => aux_hb_w_nonneg ρ U a)]

theorem aux_hb_block_integral {d s : ℕ} (H : HaarBasis d) (ρ : State d)
    (F : (Fin s → Fin d) → ℝ) :
    ∫ p, F p.2 ∂blockLaw H ρ.val s = ∫ U, (∫ a, F a ∂fixedLaw ρ.val U s) ∂H.law := by
  have := H.probability
  have := aux_hb_block_prob (s := s) H ρ
  rw [← integral_map measurable_snd.aemeasurable (measurable_of_countable F).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp_rw [aux_hb_integral]
  have hint : ∀ a : Fin s → Fin d,
      Integrable (fun U => (∏ t, basisProb ρ.val U (a t)) * F a) H.law := by
    intro a
    refine Integrable.of_bound ((aux_hb_w_meas ρ.val a).mul measurable_const).aestronglyMeasurable
      |F a| (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (aux_hb_w_nonneg ρ U a)]
    exact mul_le_of_le_one_left (abs_nonneg _) (aux_hb_w_le ρ U a)
  rw [integral_finsetSum _ (fun a _ => hint a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_mul_const, smul_eq_mul, map_measureReal_apply measurable_snd
    (measurableSet_singleton a), aux_hb_block_snd]

theorem solution {d B s : ℕ} (hd : 0 < d) (hB : 1 ≤ B) (hs : 2 ≤ s) (H : HaarBasis d) (ρ : State d) :
  mu H ρ.val 2 = (1 + powerSum ρ.val 2) / ((d : ℝ)+1) ∧
  mu H ρ.val 3 = (1 + 3 * powerSum ρ.val 2 + 2 * powerSum ρ.val 3) /
    (((d : ℝ)+1) * ((d : ℝ)+2)) ∧
  MemLp (batchEstimate (d:=d) (B:=B) (s:=s)) 2 (batchesLaw H ρ.val B s) ∧
  (∫ a, batchEstimate a ∂batchesLaw H ρ.val B s) = powerSum ρ.val 2 := by
  have htr : ∑ a, ρ.val a a = 1 := ρ.2.2
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (show d + 2 ≠ 0 by omega)
  have hp2 : ((powerSum ρ.val 2 : ℝ) : ℂ) = ∑ a, ∑ b, ρ.val a b * ρ.val b a := by
    unfold powerSum
    rw [aux_ha_tr_real]
    simp [sq, Matrix.trace, Matrix.mul_apply]
  have hp3 : ((powerSum ρ.val 3 : ℝ) : ℂ) = ∑ a, ∑ b, ∑ c, ρ.val a b * ρ.val b c * ρ.val c a := by
    unfold powerSum
    rw [aux_ha_tr_real, pow_three]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  have hmu2 : mu H ρ.val 2 = (1 + powerSum ρ.val 2) / ((d : ℝ)+1) := by
    apply Complex.ofReal_injective
    rw [aux_ha_mu hd H ρ 2 _ (fun H' => aux_ha_E2 hd H' ρ.val htr)]
    push_cast
    rw [hp2]
    field_simp
  have hmu3 : mu H ρ.val 3 = (1 + 3 * powerSum ρ.val 2 + 2 * powerSum ρ.val 3) /
      (((d : ℝ)+1) * ((d : ℝ)+2)) := by
    apply Complex.ofReal_injective
    rw [aux_ha_mu hd H ρ 3 _ (fun H' => aux_ha_E3 hd H' ρ.val htr)]
    push_cast
    rw [hp2, hp3]
    field_simp
  have hprobB : ∀ _b : Fin B, IsProbabilityMeasure (blockLaw H ρ.val s) :=
    fun _ => aux_hb_block_prob H ρ
  have hprobP : IsProbabilityMeasure (batchesLaw H ρ.val B s) := by
    unfold batchesLaw; infer_instance
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hcm : Measurable (collision (d := d) (s := s)) := measurable_of_countable _
  have hmeas : Measurable (batchEstimate (d := d) (B := B) (s := s)) := by
    unfold batchEstimate
    exact (Finset.measurable_sum _ fun b _ => (measurable_const.mul
      (hcm.comp (measurable_snd.comp (measurable_pi_apply b)))).sub measurable_const).div_const _
  set M : ℝ := ∑ x : Fin s → Fin d, |collision x| with hM
  have hMc : ∀ x : Fin s → Fin d, |collision x| ≤ M := fun x =>
    Finset.single_le_sum (f := fun x => |collision x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have hbound : ∀ a : Fin B → Unitary d × (Fin s → Fin d),
      ‖batchEstimate a‖ ≤ ((d : ℝ) + 1) * M + 1 := by
    intro a
    unfold batchEstimate
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ b : Fin B, |((d : ℝ) + 1) * collision (a b).2 - 1| ≤ ((d : ℝ) + 1) * M + 1 := by
      intro b
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1), abs_one]
      gcongr
      exact hMc _
    refine (Finset.sum_le_sum fun b _ => this b).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  refine ⟨hmu2, hmu3, MemLp.of_bound hmeas.aestronglyMeasurable _
    (Filter.Eventually.of_forall hbound), ?_⟩
  -- the expectation
  have hint_b : ∀ b : Fin B, Integrable
      (fun a : Fin B → Unitary d × (Fin s → Fin d) => ((d : ℝ) + 1) * collision (a b).2 - 1)
      (batchesLaw H ρ.val B s) := by
    intro b
    refine Integrable.of_bound ((measurable_const.mul
      (hcm.comp (measurable_snd.comp (measurable_pi_apply b)))).sub
        measurable_const).aestronglyMeasurable (((d : ℝ) + 1) * M + 1)
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1), abs_one]
    gcongr
    exact hMc _
  have hQint : Integrable (fun U => Q ρ.val U 2) H.law := by
    have := H.probability
    refine Integrable.of_bound ?_ (d : ℝ) (Filter.Eventually.of_forall fun U => ?_)
    · have : Continuous (fun U : Unitary d => Q ρ.val U 2) := by
        unfold Q basisProb; fun_prop
      exact this.aestronglyMeasurable
    · unfold Q
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
        pow_nonneg (aux_hb_q_nonneg ρ U i) 2)]
      calc ∑ i, basisProb ρ.val U i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => pow_le_one₀ (aux_hb_q_nonneg ρ U i) (aux_hb_q_le_one ρ U i)
        _ = d := by simp
  have hblock : ∫ p, (((d : ℝ) + 1) * collision p.2 - 1) ∂blockLaw H ρ.val s =
      powerSum ρ.val 2 := by
    rw [aux_hb_block_integral H ρ (fun x => ((d : ℝ) + 1) * collision x - 1)]
    have hin : ∀ U : Unitary d, ∫ x, (((d : ℝ) + 1) * collision x - 1) ∂fixedLaw ρ.val U s =
        ((d : ℝ) + 1) * Q ρ.val U 2 - 1 := by
      intro U
      have := aux_hb_fixed_prob (s := s) ρ U
      rw [integral_sub (Integrable.of_finite.const_mul _) (integrable_const _), integral_const_mul,
        (collision_statistics hd hs ρ U).2.1]
      simp
    simp_rw [hin]
    have := H.probability
    rw [integral_sub (hQint.const_mul _) (integrable_const _), integral_const_mul]
    change ((d : ℝ) + 1) * mu H ρ.val 2 - _ = _
    rw [hmu2]
    simp
    field_simp
    ring
  unfold batchEstimate
  rw [integral_div, integral_finsetSum _ (fun b _ => hint_b b)]
  have : ∀ b : Fin B, ∫ a : Fin B → Unitary d × (Fin s → Fin d),
      ((d : ℝ) + 1) * collision (a b).2 - 1 ∂batchesLaw H ρ.val B s = powerSum ρ.val 2 := by
    intro b
    have hf : Measurable (fun p : Unitary d × (Fin s → Fin d) =>
        ((d : ℝ) + 1) * collision p.2 - 1) :=
      (measurable_const.mul (hcm.comp measurable_snd)).sub measurable_const
    have := aux_hb_block_prob (s := s) H ρ
    unfold batchesLaw
    rw [integral_comp_eval (μ := fun _ : Fin B => blockLaw H ρ.val s)
      (f := fun p : Unitary d × (Fin s → Fin d) => ((d : ℝ) + 1) * collision p.2 - 1)
      hf.aestronglyMeasurable]
    exact hblock
  rw [Finset.sum_congr rfl fun b _ => this b]
  simp
  field_simp

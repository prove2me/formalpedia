-- Prove2me | solution 1 for RobustGeneralization.GaussLower.theorem11_robust_error_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T22:59:26.184262+00:00
-- url     : https://prove2.me/submissions/ea1bf7bb-6c65-41ee-809a-a753e8e577f2

import Mathlib
import Definitions.hex_d1.hex_ea.Def_RobustGeneralization_GaussLower_Model
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace RobustGeneralization.GaussLower.EqTwo
open RobustGeneralization.GaussLower

lemma cf {d : ℕ} (t : E d) :
    ∫ x, Complex.exp (((⟪t, x⟫ : ℝ) : ℂ) * Complex.I) ∂(stdGaussian (E d))
      = Complex.exp (((-(‖t‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  have h := charFun_stdGaussian (E := E d) t
  rw [charFun_apply] at h
  simp_rw [real_inner_comm t] at h
  rw [h]; push_cast; ring_nf

lemma gl {d n : ℕ} (a : E d) (c : Fin n → E d) (e : E d) :
    ∫ x, Complex.exp (((⟪a, x.1.1⟫ + ∑ i, ⟪c i, x.1.2 i⟫ + ⟪e, x.2⟫ : ℝ) : ℂ) * Complex.I)
      ∂(((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d)))
      = Complex.exp (((-(‖a‖ ^ 2 + ∑ i, ‖c i‖ ^ 2 + ‖e‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  have h1 : ∀ x : (E d × (Fin n → E d)) × E d,
      Complex.exp (((⟪a, x.1.1⟫ + ∑ i, ⟪c i, x.1.2 i⟫ + ⟪e, x.2⟫ : ℝ) : ℂ) * Complex.I)
      = (Complex.exp (((⟪a, x.1.1⟫ : ℝ) : ℂ) * Complex.I) *
          ∏ i, Complex.exp (((⟪c i, x.1.2 i⟫ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((⟪e, x.2⟫ : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [← Finset.sum_mul]; push_cast; ring
  simp_rw [h1]
  rw [integral_prod_mul (fun p : E d × (Fin n → E d) =>
      Complex.exp (((⟪a, p.1⟫ : ℝ) : ℂ) * Complex.I) *
          ∏ i, Complex.exp (((⟪c i, p.2 i⟫ : ℝ) : ℂ) * Complex.I))
      (fun y : E d => Complex.exp (((⟪e, y⟫ : ℝ) : ℂ) * Complex.I))]
  rw [integral_prod_mul (fun θ : E d => Complex.exp (((⟪a, θ⟫ : ℝ) : ℂ) * Complex.I))
      (fun ε : Fin n → E d => ∏ i, Complex.exp (((⟪c i, ε i⟫ : ℝ) : ℂ) * Complex.I))]
  rw [integral_fintype_prod_eq_prod (fun i (y : E d) =>
      Complex.exp (((⟪c i, y⟫ : ℝ) : ℂ) * Complex.I))]
  simp_rw [cf]
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast
  simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

lemma decomp {d n : ℕ} (L : StrongDual ℝ (E d × (Fin n → E d))) :
    ∃ (a : E d) (b : Fin n → E d), ∀ θ z, L (θ, z) = ⟪a, θ⟫ + ∑ i, ⟪b i, z i⟫ := by
  refine ⟨(InnerProductSpace.toDual ℝ (E d)).symm (L.comp (ContinuousLinearMap.inl ℝ _ _)),
    fun i => (InnerProductSpace.toDual ℝ (E d)).symm
      (L.comp ((ContinuousLinearMap.inr ℝ _ _).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => E d) i))), ?_⟩
  intro θ z
  simp only [InnerProductSpace.toDual_symm_apply]
  have : (θ, z) = (θ, 0) + (0, ∑ i, Pi.single i (z i)) := by
    simp [Finset.univ_sum_single]
  have h2 : ((0 : E d), ∑ i, Pi.single i (z i)) = ∑ i, ((0 : E d), (Pi.single i (z i) : Fin n → E d)) := by
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  conv_lhs => rw [this, map_add, h2, map_sum]
  simp

lemma normid {d n : ℕ} (σ : ℝ) (hσ : 0 < σ) (a : E d) (b : Fin n → E d) :
    ‖a + ∑ i, b i‖ ^ 2 + ∑ i, ‖σ • b i‖ ^ 2 + ‖(0 : E d)‖ ^ 2
      = ‖∑ i, ((σ ^ 2 + n)⁻¹ • a + b i)‖ ^ 2 + ∑ i, ‖σ • ((σ ^ 2 + n)⁻¹ • a + b i)‖ ^ 2
        + ‖(σ / Real.sqrt (σ ^ 2 + n)) • a‖ ^ 2 := by
  have hp : 0 < σ ^ 2 + (n : ℝ) := by positivity
  have hs : (σ / Real.sqrt (σ ^ 2 + n)) ^ 2 = σ ^ 2 / (σ ^ 2 + n) := by
    rw [div_pow, Real.sq_sqrt hp.le]
  generalize hc : (σ ^ 2 + (n : ℝ))⁻¹ = c
  have hcn : c * (σ ^ 2 + n) = 1 := by rw [← hc]; field_simp
  generalize hS : ∑ i, b i = S
  have e1 : ∑ i, ((c • a + b i)) = ((n : ℝ) * c) • a + S := by
    rw [Finset.sum_add_distrib, hS]; simp [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  have e2 : ∀ i, ‖σ • (c • a + b i)‖ ^ 2
      = σ ^ 2 * (c ^ 2 * ‖a‖ ^ 2 + 2 * c * ⟪a, b i⟫ + ‖b i‖ ^ 2) := by
    intro i
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, norm_smul, inner_smul_left,
      mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]; ring
  have e3 : ∑ i, ⟪a, b i⟫ = ⟪a, S⟫ := by rw [← hS, inner_sum]
  have e4 : ∑ i, ‖σ • b i‖ ^ 2 = σ ^ 2 * ∑ i, ‖b i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e5 : ∑ i, ‖σ • (c • a + b i)‖ ^ 2
      = σ ^ 2 * ((n : ℝ) * c ^ 2 * ‖a‖ ^ 2 + 2 * c * ⟪a, S⟫ + ∑ i, ‖b i‖ ^ 2) := by
    simp_rw [e2]
    have h6 : ∑ x, 2 * c * ⟪a, b x⟫ = 2 * c * ⟪a, S⟫ := by rw [← e3, Finset.mul_sum]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, h6]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [e1, e4, e5, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hs, norm_zero]
  simp only [conj_trivial, Real.norm_natCast, Nat.abs_cast]
  rw [← hc]
  field_simp
  ring

variable {d n : ℕ}

def Ψ (σ : ℝ) (θ : E d) (ε : Fin n → E d) : Fin n → E d := fun i => θ + σ • ε i

def Φ1 (σ : ℝ) (x : (E d × (Fin n → E d)) × E d) : E d × (Fin n → E d) :=
  (x.1.1, Ψ σ x.1.1 x.1.2)

noncomputable def Φ2 (σ : ℝ) (x : (E d × (Fin n → E d)) × E d) : E d × (Fin n → E d) :=
  ((σ ^ 2 + n)⁻¹ • ∑ i, Ψ σ x.1.1 x.1.2 i + (σ / Real.sqrt (σ ^ 2 + n)) • x.2, Ψ σ x.1.1 x.1.2)

lemma contΨ (σ : ℝ) : Continuous (fun p : E d × (Fin n → E d) => Ψ σ p.1 p.2) := by
  unfold Ψ; fun_prop

lemma contΦ1 (σ : ℝ) : Continuous (Φ1 (d := d) (n := n) σ) := by
  unfold Φ1 Ψ; fun_prop

lemma contΦ2 (σ : ℝ) : Continuous (Φ2 (d := d) (n := n) σ) := by
  unfold Φ2 Ψ; fun_prop

lemma law_eq (σ : ℝ) (hσ : 0 < σ) :
    (((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d))).map (Φ1 σ) =
    (((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d))).map (Φ2 σ) := by
  apply Measure.ext_of_charFunDual
  ext L
  obtain ⟨a, b, hL⟩ := decomp L
  have hc : Continuous (fun v : E d × (Fin n → E d) => Complex.exp (((L v : ℝ) : ℂ) * Complex.I)) := by
    have := L.continuous; fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_map (contΦ1 σ).measurable.aemeasurable
    hc.aestronglyMeasurable, integral_map (contΦ2 σ).measurable.aemeasurable hc.aestronglyMeasurable]
  have e1 : ∀ x : (E d × (Fin n → E d)) × E d, L (Φ1 σ x) =
      ⟪a + ∑ i, b i, x.1.1⟫ + ∑ i, ⟪σ • b i, x.1.2 i⟫ + ⟪(0 : E d), x.2⟫ := by
    intro x
    simp only [Φ1, Ψ, hL]
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, inner_zero_left,
      Finset.sum_add_distrib, sum_inner, conj_trivial, Finset.mul_sum]
    ring
  have e2 : ∀ x : (E d × (Fin n → E d)) × E d, L (Φ2 σ x) =
      ⟪∑ i, ((σ ^ 2 + n)⁻¹ • a + b i), x.1.1⟫ +
        ∑ i, ⟪σ • ((σ ^ 2 + n)⁻¹ • a + b i), x.1.2 i⟫ + ⟪(σ / Real.sqrt (σ ^ 2 + n)) • a, x.2⟫ := by
    intro x
    simp only [Φ2, Ψ, hL]
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, inner_zero_left,
      Finset.sum_add_distrib, sum_inner, inner_sum, conj_trivial, Finset.mul_sum, mul_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, RCLike.conj_to_real]
    ring
  simp_rw [e1, e2]
  rw [gl, gl]
  congr 2
  rw [normid σ hσ a b]

lemma measΨ (σ : ℝ) : Measurable (fun p : E d × (Fin n → E d) => Ψ σ p.1 p.2) :=
  (contΨ σ).measurable

lemma pi_gv (σ : ℝ) (θ : E d) :
    (Measure.pi fun _ : Fin n => gaussVec θ σ) =
      (Measure.pi fun _ : Fin n => stdGaussian (E d)).map (fun ε => Ψ σ θ ε) := by
  unfold gaussVec
  exact (Measure.pi_map_pi (μ := fun _ : Fin n => stdGaussian (E d))
    (f := fun _ v => θ + σ • v) (fun _ => by fun_prop)).symm

lemma measΨθ (σ : ℝ) (θ : E d) : Measurable (fun ε : Fin n → E d => Ψ σ θ ε) := by
  unfold Ψ; fun_prop

lemma kernel_meas (σ : ℝ) :
    Measurable (fun θ : E d => Measure.pi fun _ : Fin n => gaussVec θ σ) := by
  simp_rw [pi_gv]
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [Measure.map_apply (measΨθ σ _) hs]
  exact measurable_measure_prodMk_left (ν := Measure.pi fun _ : Fin n => stdGaussian (E d))
    (s := (fun p : E d × (Fin n → E d) => Ψ σ p.1 p.2) ⁻¹' s) ((measΨ σ) hs)

theorem main (d n : ℕ) (σ : ℝ) (hσ : 0 < σ)
    (F : E d × (Fin n → E d) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ θ, ∫⁻ z, F (θ, z) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ) ∂(stdGaussian (E d)) =
      ∫⁻ z, ∫⁻ θ, F (θ, z) ∂(posterior z σ) ∂(sampleMarginal d n σ) := by
  have inner : ∀ (θ : E d) (h : (Fin n → E d) → ℝ≥0∞), Measurable h →
      ∫⁻ z, h z ∂(Measure.pi fun _ : Fin n => gaussVec θ σ)
        = ∫⁻ ε, h (Ψ σ θ ε) ∂(Measure.pi fun _ : Fin n => stdGaussian (E d)) := by
    intro θ h hh
    rw [pi_gv, lintegral_map hh (measΨθ σ θ)]
  have hL : ∫⁻ θ, ∫⁻ z, F (θ, z) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ) ∂(stdGaussian (E d))
      = ∫⁻ x, F (Φ1 σ x) ∂(((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d))) := by
    have m1 : Measurable fun x : (E d × (Fin n → E d)) × E d => F (Φ1 σ x) :=
      hF.comp (contΦ1 σ).measurable
    rw [lintegral_prod _ m1.aemeasurable]
    simp only [Φ1, lintegral_const, measure_univ, mul_one]
    have m3 : Measurable (fun x : E d × (Fin n → E d) => F (x.1, Ψ σ x.1 x.2)) :=
      hF.comp (measurable_fst.prodMk (measΨ σ))
    rw [lintegral_prod (fun x : E d × (Fin n → E d) => F (x.1, Ψ σ x.1 x.2)) m3.aemeasurable]
    refine lintegral_congr fun θ => ?_
    exact inner θ (fun z => F (θ, z)) (hF.comp measurable_prodMk_left)
  have hR : ∫⁻ z, ∫⁻ θ, F (θ, z) ∂(posterior z σ) ∂(sampleMarginal d n σ)
      = ∫⁻ x, F (Φ2 σ x) ∂(((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d))) := by
    have hpost : ∀ z : Fin n → E d, ∫⁻ θ, F (θ, z) ∂(posterior z σ)
        = ∫⁻ ξ, F ((σ ^ 2 + n)⁻¹ • ∑ i, z i + (σ / Real.sqrt (σ ^ 2 + n)) • ξ, z)
            ∂(stdGaussian (E d)) := by
      intro z
      unfold posterior gaussVec
      rw [lintegral_map (f := fun θ : E d => F (θ, z))
        (g := fun v : E d => (σ ^ 2 + n)⁻¹ • ∑ i, z i + (σ / Real.sqrt (σ ^ 2 + n)) • v)
        (hF.comp measurable_prodMk_right) (by fun_prop)]
    have hg : Measurable fun z : Fin n → E d => ∫⁻ ξ,
        F ((σ ^ 2 + n)⁻¹ • ∑ i, z i + (σ / Real.sqrt (σ ^ 2 + n)) • ξ, z) ∂(stdGaussian (E d)) :=
      Measurable.lintegral_prod_right'
        (f := fun p : (Fin n → E d) × E d =>
          F ((σ ^ 2 + n)⁻¹ • ∑ i, p.1 i + (σ / Real.sqrt (σ ^ 2 + n)) • p.2, p.1))
        (hF.comp (by fun_prop))
    simp_rw [hpost]
    unfold sampleMarginal
    rw [Measure.lintegral_bind (kernel_meas σ).aemeasurable hg.aemeasurable]
    have m2 : Measurable fun x : (E d × (Fin n → E d)) × E d => F (Φ2 σ x) :=
      hF.comp (contΦ2 σ).measurable
    rw [lintegral_prod _ m2.aemeasurable]
    have hh : Measurable fun p : E d × (Fin n → E d) => ∫⁻ ξ, F (Φ2 σ (p, ξ)) ∂(stdGaussian (E d)) :=
      Measurable.lintegral_prod_right' (f := fun x : (E d × (Fin n → E d)) × E d => F (Φ2 σ x))
        m2
    rw [lintegral_prod _ hh.aemeasurable]
    refine lintegral_congr fun θ => ?_
    rw [inner θ _ hg]
    rfl
  rw [hL, hR, ← lintegral_map hF (contΦ1 σ).measurable, ← lintegral_map hF (contΦ2 σ).measurable,
    law_eq σ hσ]

end RobustGeneralization.GaussLower.EqTwo

open scoped ENNReal RealInnerProductSpace
namespace RobustGeneralization.GaussLower.RobLB
open RobustGeneralization.GaussLower
variable {d n : ℕ}
def Qs (g : (Fin n → E d × Bool) → E d → Bool) (ε : ℝ) (v : Bool) :
    Set ((Fin n → E d × Bool) × E d) :=
  {q | g q.1 q.2 = v ∨ 0 < (volume : Measure (E d)) {x' | g q.1 x' = v ∧ ∀ i, |x' i - q.2 i| < ε}}

lemma meas_coord (i : Fin d) : Measurable (fun x : E d => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

lemma meas_Qs (g : (Fin n → E d × Bool) → E d → Bool)
    (hg : Measurable (fun q : (Fin n → E d × Bool) × E d => g q.1 q.2)) (ε : ℝ) (v : Bool) :
    MeasurableSet (Qs g ε v) := by
  have hT : MeasurableSet {r : ((Fin n → E d × Bool) × E d) × E d |
      g r.1.1 r.2 = v ∧ ∀ i, |r.2 i - r.1.2 i| < ε} := by
    show MeasurableSet ({r : ((Fin n → E d × Bool) × E d) × E d | g r.1.1 r.2 = v} ∩
      {r : ((Fin n → E d × Bool) × E d) × E d | ∀ i, |r.2 i - r.1.2 i| < ε})
    refine MeasurableSet.inter ?_ ?_
    · exact (hg.comp (measurable_fst.fst.prodMk measurable_snd)) (measurableSet_singleton v)
    · have : ∀ i : Fin d, MeasurableSet {r : ((Fin n → E d × Bool) × E d) × E d |
          |r.2 i - r.1.2 i| < ε} := fun i =>
        measurableSet_lt (((meas_coord i).comp measurable_snd).sub
          ((meas_coord i).comp (measurable_snd.comp measurable_fst))).abs measurable_const
      have h2 := MeasurableSet.iInter this
      have e : {r : ((Fin n → E d × Bool) × E d) × E d | ∀ i, |r.2 i - r.1.2 i| < ε}
          = ⋂ i : Fin d, {r : ((Fin n → E d × Bool) × E d) × E d | |r.2 i - r.1.2 i| < ε} := by
        ext r; simp
      rw [e]; exact h2
  have hm := measurable_measure_prodMk_left (ν := (volume : Measure (E d))) hT
  unfold Qs
  exact (hg (measurableSet_singleton v)).union (measurableSet_lt measurable_const hm)

lemma Qs_sub (g : (Fin n → E d × Bool) → E d → Bool) (ε : ℝ) (hε : 0 ≤ ε) (v : Bool)
    (S : Fin n → E d × Bool) (x : E d) (h : (S, x) ∈ Qs g ε v) :
    ∃ x' ∈ linfBall x ε, g S x' = v := by
  rcases h with h | h
  · exact ⟨x, fun i => by simpa using hε, h⟩
  · have : ({x' : E d | g S x' = v ∧ ∀ i, |x' i - x i| < ε} : Set (E d)).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne] at h
    obtain ⟨x', h1, h2⟩ := this
    exact ⟨x', fun i => (h2 i).le, h1⟩

lemma Qs_sep (g : (Fin n → E d × Bool) → E d → Bool) (ε : ℝ) (S : Fin n → E d × Bool)
    (a b : E d) (ha : (S, a) ∉ Qs g ε false) (hb : (S, b) ∉ Qs g ε true)
    (h : a = b ∨ ∀ i, |a i - b i| < 2 * ε) : False := by
  simp only [Qs, Set.mem_setOf_eq, not_or, not_lt, nonpos_iff_eq_zero] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rcases h with h | h
  · subst h
    rw [Bool.not_eq_false] at ha1
    rw [Bool.not_eq_true] at hb1
    rw [ha1] at hb1; exact Bool.noConfusion hb1
  · set U : Set (E d) := {x' | ∀ i, |x' i - a i| < ε ∧ |x' i - b i| < ε} with hU
    have hUo : IsOpen U := by
      have : U = ⋂ i, ({x' : E d | |x' i - a i| < ε} ∩ {x' : E d | |x' i - b i| < ε}) := by
        ext x; simp [hU, forall_and]
      rw [this]
      refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
      · exact isOpen_lt (by fun_prop) continuous_const
      · exact isOpen_lt (by fun_prop) continuous_const
    have hne : U.Nonempty := by
      refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have e1 : ((1 / 2 : ℝ) • (a + b)) i - a i = (b i - a i) / 2 := by
        simp; ring
      have e2 : ((1 / 2 : ℝ) • (a + b)) i - b i = (a i - b i) / 2 := by
        simp; ring
      have hi := h i
      have h3 : |b i - a i| = |a i - b i| := abs_sub_comm _ _
      rw [e1, e2, abs_div, abs_div, abs_two, h3]
      constructor <;> linarith
    have hpos : 0 < (volume : Measure (E d)) U := hUo.measure_pos _ hne
    have hsub : U ⊆ {x' | g S x' = false ∧ ∀ i, |x' i - a i| < ε} ∪
        {x' | g S x' = true ∧ ∀ i, |x' i - b i| < ε} := by
      intro x hx
      cases hgx : g S x
      · exact Or.inl ⟨hgx, fun i => (hx i).1⟩
      · exact Or.inr ⟨hgx, fun i => (hx i).2⟩
    have := (measure_mono (μ := (volume : Measure (E d))) hsub).trans (measure_union_le _ _)
    rw [ha2, hb2] at this
    simp at this
    exact absurd hpos (by simp [this])

noncomputable def beta : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

def sgn (b : Bool) : ℝ := if b then 1 else -1

def Sfun (p : (Fin n → Bool) × (Fin n → E d)) : Fin n → E d × Bool :=
  fun j => (sgn (p.1 j) • p.2 j, p.1 j)

noncomputable def Hf (g : (Fin n → E d × Bool) → E d → Bool) (σ ε : ℝ) (θ : E d)
    (S : Fin n → E d × Bool) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * stdGaussian (E d) {η | (S, θ + σ • η) ∈ Qs g ε false} +
    (1 / 2 : ℝ≥0∞) * stdGaussian (E d) {η | (S, -θ + σ • η) ∈ Qs g ε true}

lemma beta_prob : IsProbabilityMeasure beta := by
  constructor
  simp [beta]
  exact ENNReal.inv_two_add_inv_two

lemma measurable_sgn : Measurable sgn := measurable_from_top

lemma meas_Sfun : Measurable (Sfun (d := d) (n := n)) := by
  unfold Sfun
  refine measurable_pi_lambda _ fun j => Measurable.prodMk ?_ ?_
  · exact (measurable_sgn.comp ((measurable_pi_apply j).comp measurable_fst)).smul
      ((measurable_pi_apply j).comp measurable_snd)
  · exact (measurable_pi_apply j).comp measurable_fst

instance gaussVec_prob (θ : E d) (σ : ℝ) : IsProbabilityMeasure (gaussVec θ σ) := by
  unfold gaussVec
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma std_neg : (stdGaussian (E d)).map (fun v => -v) = stdGaussian (E d) := by
  have := stdGaussian_map (E := E d) (F := E d) (LinearIsometryEquiv.neg ℝ)
  simpa using this

lemma gaussVec_neg (θ : E d) (σ : ℝ) :
    gaussVec (-θ) σ = (gaussVec θ σ).map (fun x => -x) := by
  unfold gaussVec
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  conv_lhs => rw [← std_neg (d := d)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext v i
  simp
  ring

def phi (p : Bool × E d) : E d × Bool := (sgn p.1 • p.2, p.1)

lemma meas_phi : Measurable (phi (d := d)) :=
  (measurable_sgn.comp measurable_fst).smul measurable_snd |>.prodMk measurable_fst

lemma gaussModel_eq (θ : E d) (σ : ℝ) :
    gaussModel θ σ = (beta.prod (gaussVec θ σ)).map phi := by
  have hm : ∀ b : Bool, Measurable (fun z : E d => phi (b, z)) := fun b =>
    meas_phi.comp measurable_prodMk_left
  unfold beta
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_add _ _ meas_phi, Measure.map_smul, Measure.map_smul,
    Measure.map_map meas_phi measurable_prodMk_left, Measure.map_map meas_phi measurable_prodMk_left]
  unfold gaussModel
  congr 2
  · congr 1
    funext z; simp [phi, sgn]
  · rw [gaussVec_neg, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z; simp [phi, sgn]

lemma pi_model_eq (θ : E d) (σ : ℝ) :
    Measure.pi (fun _ : Fin n => gaussModel θ σ) =
      ((Measure.pi fun _ : Fin n => beta).prod (Measure.pi fun _ : Fin n => gaussVec θ σ)).map
        Sfun := by
  have := beta_prob
  simp_rw [gaussModel_eq]
  rw [← Measure.pi_map_pi (μ := fun _ : Fin n => beta.prod (gaussVec θ σ))
    (f := fun _ => phi) (fun _ => meas_phi.aemeasurable)]
  have hmp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow (α := Bool) (β := E d)
    (γ := Fin n) (fun _ => beta) (fun _ => gaussVec θ σ)
  rw [← hmp.map_eq, Measure.map_map meas_Sfun hmp.measurable]
  congr 1

lemma std_pre (A : Set (E d)) (hA : MeasurableSet A) (θ : E d) (σ : ℝ) :
    stdGaussian (E d) {η | θ + σ • η ∈ A} = gaussVec θ σ A := by
  unfold gaussVec
  rw [Measure.map_apply (by fun_prop) hA]
  rfl

lemma sec_meas (g : (Fin n → E d × Bool) → E d → Bool)
    (hg : Measurable (fun q : (Fin n → E d × Bool) × E d => g q.1 q.2)) (ε : ℝ) (v : Bool)
    (S : Fin n → E d × Bool) : MeasurableSet {x : E d | (S, x) ∈ Qs g ε v} :=
  (measurable_prodMk_left (x := S)) (meas_Qs g hg ε v)

lemma Hf_le (g : (Fin n → E d × Bool) → E d → Bool)
    (hg : Measurable (fun q : (Fin n → E d × Bool) × E d => g q.1 q.2)) (σ ε : ℝ) (hε : 0 ≤ ε)
    (θ : E d) (S : Fin n → E d × Bool) :
    Hf g σ ε θ S ≤ robustErr (gaussModel θ σ) (g S) ε := by
  unfold robustErr gaussModel Hf
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_)
  · have h1 := std_pre {x : E d | (S, x) ∈ Qs g ε false} (sec_meas g hg ε false S) θ σ
    simp only [Set.mem_setOf_eq] at h1
    rw [h1]
    refine le_trans (measure_mono ?_) (Measure.le_map_apply (by fun_prop) _)
    intro x hx
    obtain ⟨x', h1, h2⟩ := Qs_sub g ε hε false S x hx
    exact ⟨x', h1, by simp [h2]⟩
  · have h1 := std_pre {x : E d | (S, x) ∈ Qs g ε true} (sec_meas g hg ε true S) (-θ) σ
    simp only [Set.mem_setOf_eq] at h1
    rw [h1]
    refine le_trans (measure_mono ?_) (Measure.le_map_apply (by fun_prop) _)
    intro x hx
    obtain ⟨x', h1, h2⟩ := Qs_sub g ε hε true S x hx
    exact ⟨x', h1, by simp [h2]⟩

lemma Hf_meas (g : (Fin n → E d × Bool) → E d → Bool)
    (hg : Measurable (fun q : (Fin n → E d × Bool) × E d => g q.1 q.2)) (σ ε : ℝ) :
    Measurable (fun p : E d × (Fin n → E d × Bool) => Hf g σ ε p.1 p.2) := by
  unfold Hf
  refine Measurable.add (Measurable.const_mul ?_ _) (Measurable.const_mul ?_ _)
  · have hT : MeasurableSet {r : (E d × (Fin n → E d × Bool)) × E d |
        (r.1.2, r.1.1 + σ • r.2) ∈ Qs g ε false} :=
      (show Measurable (fun r : (E d × (Fin n → E d × Bool)) × E d =>
        (r.1.2, r.1.1 + σ • r.2)) by fun_prop) (meas_Qs g hg ε false)
    exact measurable_measure_prodMk_left (ν := stdGaussian (E d)) hT
  · have hT : MeasurableSet {r : (E d × (Fin n → E d × Bool)) × E d |
        (r.1.2, -r.1.1 + σ • r.2) ∈ Qs g ε true} :=
      (show Measurable (fun r : (E d × (Fin n → E d × Bool)) × E d =>
        (r.1.2, -r.1.1 + σ • r.2)) by fun_prop) (meas_Qs g hg ε true)
    exact measurable_measure_prodMk_left (ν := stdGaussian (E d)) hT

lemma post_bound (g : (Fin n → E d × Bool) → E d → Bool)
    (hg : Measurable (fun q : (Fin n → E d × Bool) × E d => g q.1 q.2)) (σ ε : ℝ) (m : E d)
    (s : ℝ) (S : Fin n → E d × Bool) (hm : m = 0 ∨ ∀ i, |m i| < ε) :
    (1 / 2 : ℝ≥0∞) ≤ ∫⁻ θ, Hf g σ ε θ S ∂(gaussVec m s) := by
  have hH : Measurable (fun θ : E d => Hf g σ ε θ S) :=
    (Hf_meas g hg σ ε).comp measurable_prodMk_right
  unfold gaussVec
  rw [lintegral_map hH (by fun_prop)]
  set std := stdGaussian (E d) with hstd
  set A : E d → ℝ≥0∞ := fun ξ => std {η | (S, m + s • ξ + σ • η) ∈ Qs g ε false} with hAdef
  set B : E d → ℝ≥0∞ := fun ξ => std {η | (S, -(m + s • ξ) + σ • η) ∈ Qs g ε true} with hBdef
  have hA : Measurable A := by
    have hT : MeasurableSet {r : E d × E d | (S, m + s • r.1 + σ • r.2) ∈ Qs g ε false} :=
      (show Measurable (fun r : E d × E d => (S, m + s • r.1 + σ • r.2)) by fun_prop)
        (meas_Qs g hg ε false)
    exact measurable_measure_prodMk_left (ν := std) hT
  have hB : Measurable B := by
    have hT : MeasurableSet {r : E d × E d | (S, -(m + s • r.1) + σ • r.2) ∈ Qs g ε true} :=
      (show Measurable (fun r : E d × E d => (S, -(m + s • r.1) + σ • r.2)) by fun_prop)
        (meas_Qs g hg ε true)
    exact measurable_measure_prodMk_left (ν := std) hT
  have hsum : ∀ ξ, 1 ≤ A ξ + B (-ξ) := by
    intro ξ
    have hcov : ({η : E d | (S, m + s • ξ + σ • η) ∈ Qs g ε false} ∪
        {η : E d | (S, -(m + s • (-ξ)) + σ • η) ∈ Qs g ε true}) = Set.univ := by
      ext η
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      by_contra hcon
      push_neg at hcon
      refine Qs_sep g ε S (m + s • ξ + σ • η) (-(m + s • (-ξ)) + σ • η) hcon.1 hcon.2 ?_
      rcases hm with h0 | hlt
      · left; subst h0; simp
      · right; intro i
        have e : (m + s • ξ + σ • η) i - (-(m + s • (-ξ)) + σ • η) i = 2 * m i := by
          simp; ring
        rw [e, abs_mul, abs_two]
        have := hlt i
        linarith
    have h1 : (1 : ℝ≥0∞) = std Set.univ := by simp
    rw [h1, ← hcov]
    exact measure_union_le _ _
  have hint : ∫⁻ ξ, B ξ ∂std = ∫⁻ ξ, B (-ξ) ∂std := by
    have h := lintegral_map (μ := std) hB (measurable_neg : Measurable (fun v : E d => -v))
    have hn : std.map (fun v : E d => -v) = std := std_neg
    rw [hn] at h
    exact h
  have hsplit : ∫⁻ ξ, Hf g σ ε (m + s • ξ) S ∂std =
      (1 / 2 : ℝ≥0∞) * ∫⁻ ξ, A ξ ∂std + (1 / 2 : ℝ≥0∞) * ∫⁻ ξ, B ξ ∂std := by
    unfold Hf
    rw [lintegral_add_left (hA.const_mul _), lintegral_const_mul _ hA, lintegral_const_mul _ hB]
  rw [hsplit, hint, ← mul_add, ← lintegral_add_left hA]
  calc (1 / 2 : ℝ≥0∞) = (1 / 2) * ∫⁻ _ : E d, (1 : ℝ≥0∞) ∂std := by simp
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono hsum)

lemma gl2 (a : E d) (c : Fin n → E d) :
    ∫ x, Complex.exp (((⟪a, x.1⟫ + ∑ i, ⟪c i, x.2 i⟫ : ℝ) : ℂ) * Complex.I)
      ∂((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d)))
      = Complex.exp (((-(‖a‖ ^ 2 + ∑ i, ‖c i‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  have h1 : ∀ x : E d × (Fin n → E d),
      Complex.exp (((⟪a, x.1⟫ + ∑ i, ⟪c i, x.2 i⟫ : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((⟪a, x.1⟫ : ℝ) : ℂ) * Complex.I) *
          ∏ i, Complex.exp (((⟪c i, x.2 i⟫ : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1; rw [← Finset.sum_mul]; push_cast; ring
  simp_rw [h1]
  rw [integral_prod_mul (fun θ : E d => Complex.exp (((⟪a, θ⟫ : ℝ) : ℂ) * Complex.I))
      (fun ε : Fin n → E d => ∏ i, Complex.exp (((⟪c i, ε i⟫ : ℝ) : ℂ) * Complex.I))]
  rw [integral_fintype_prod_eq_prod (fun i (y : E d) =>
      Complex.exp (((⟪c i, y⟫ : ℝ) : ℂ) * Complex.I))]
  simp_rw [EqTwo.cf]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1; push_cast
  simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

noncomputable def Xf (σ : ℝ) (p : E d × (Fin n → E d)) : E d :=
  (σ ^ 2 + n)⁻¹ • ∑ i, (p.1 + σ • p.2 i)

lemma law_Xf (σ : ℝ) (hσ : 0 < σ) :
    ((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).map (Xf σ) =
      (stdGaussian (E d)).map (fun v => Real.sqrt (n / (σ ^ 2 + n)) • v) := by
  have hp : 0 < σ ^ 2 + (n : ℝ) := by positivity
  have hX : Continuous (Xf (d := d) (n := n) σ) := by unfold Xf; fun_prop
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_smul, charFun_stdGaussian, charFun_apply,
    integral_map hX.measurable.aemeasurable
      (by fun_prop : Continuous fun x : E d => Complex.exp (⟪x, t⟫ * Complex.I)).aestronglyMeasurable]
  have hin : ∀ x : E d × (Fin n → E d), ⟪Xf σ x, t⟫ =
      ⟪(n * (σ ^ 2 + n)⁻¹) • t, x.1⟫ + ∑ i, ⟪(σ * (σ ^ 2 + n)⁻¹) • t, x.2 i⟫ := by
    intro x
    simp only [Xf, inner_add_right, inner_smul_left, inner_smul_right, inner_sum,
      Finset.sum_add_distrib, conj_trivial, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, real_inner_comm t]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hin]
  have hs : Real.sqrt (n / (σ ^ 2 + n)) ^ 2 = n / (σ ^ 2 + n) := Real.sq_sqrt (by positivity)
  have key : (-(‖((n : ℝ) * (σ ^ 2 + n)⁻¹) • t‖ ^ 2 + ∑ i : Fin n, ‖(σ * (σ ^ 2 + n)⁻¹) • t‖ ^ 2) / 2 : ℝ)
      = -(‖Real.sqrt (n / (σ ^ 2 + n)) • t‖ ^ 2) / 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [gl2, key]
  push_cast
  ring

lemma coord_null (i : Fin d) (p : ℝ) : stdGaussian (E d) {v | v i = p} = 0 := by
  rw [← map_pi_eq_stdGaussian (ι := Fin d)]
  have hm : Measurable (fun x : Fin d → ℝ => WithLp.toLp 2 x) := by fun_prop
  rw [Measure.map_apply hm (by
    exact measurableSet_eq_fun (meas_coord i) measurable_const)]
  have h2 : (WithLp.toLp 2 ⁻¹' {v : E d | v i = p}) = (fun x : Fin d → ℝ => x i) ⁻¹' {p} := by
    ext x; simp
  rw [h2, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton p)]
  have := (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq
  rw [this]
  have hac := gaussianReal_absolutelyContinuous 0 (one_ne_zero (α := NNReal))
  exact hac (Real.volume_singleton)

lemma sampleMarginal_apply (σ : ℝ) (T : Set (Fin n → E d)) (hT : MeasurableSet T) :
    sampleMarginal d n σ T =
      ((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d)))
        {p | (fun ε => EqTwo.Ψ σ p.1 ε) p.2 ∈ T} := by
  unfold sampleMarginal
  rw [Measure.bind_apply hT (EqTwo.kernel_meas σ).aemeasurable]
  have hmeas : MeasurableSet {p : E d × (Fin n → E d) | EqTwo.Ψ σ p.1 p.2 ∈ T} :=
    (EqTwo.measΨ σ) hT
  rw [Measure.prod_apply hmeas]
  refine lintegral_congr fun θ => ?_
  rw [EqTwo.pi_gv, Measure.map_apply (EqTwo.measΨθ σ θ) hT]
  rfl

def Aset (ε : ℝ) : Set (E d) := {m | m = 0 ∨ ∀ i, |m i| < ε}

lemma meas_Aset (ε : ℝ) : MeasurableSet (Aset (d := d) ε) := by
  have h1 : MeasurableSet {m : E d | m = 0} := measurableSet_singleton _
  have h2 : MeasurableSet {m : E d | ∀ i, |m i| < ε} := by
    have : {m : E d | ∀ i, |m i| < ε} = ⋂ i : Fin d, {m : E d | |m i| < ε} := by
      ext m; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_lt (meas_coord i).abs measurable_const
  exact h1.union h2

noncomputable def X0 (σ : ℝ) (z : Fin n → E d) : E d := (σ ^ 2 + n)⁻¹ • ∑ i, z i

lemma law_bound (σ ε : ℝ) (hσ : 0 < σ) :
    stdGaussian (E d) {v | ∀ i, Real.sqrt (n / (σ ^ 2 + n)) * |v i| ≤ ε} ≤
      sampleMarginal d n σ (X0 σ ⁻¹' Aset ε) := by
  have hX0 : Measurable (X0 (d := d) (n := n) σ) := by unfold X0; fun_prop
  have hT : MeasurableSet (X0 (d := d) (n := n) σ ⁻¹' Aset ε) := hX0 (meas_Aset ε)
  rw [sampleMarginal_apply σ _ hT]
  have hXf : Measurable (Xf (d := d) (n := n) σ) := by unfold Xf; fun_prop
  have e1 : {p : E d × (Fin n → E d) | (fun ε' => EqTwo.Ψ σ p.1 ε') p.2 ∈ X0 σ ⁻¹' Aset ε}
      = Xf σ ⁻¹' Aset ε := by
    ext p; simp [X0, Xf, EqTwo.Ψ]
  rw [e1, ← Measure.map_apply hXf (meas_Aset ε), law_Xf σ hσ,
    Measure.map_apply (by fun_prop) (meas_Aset ε)]
  set c := Real.sqrt (n / (σ ^ 2 + n)) with hc
  by_cases hn : n = 0
  · have hc0 : c = 0 := by simp [hc, hn]
    refine measure_mono ?_
    intro v _
    show c • v ∈ Aset ε
    left; simp [hc0]
  · have hcpos : 0 < c := by
      apply Real.sqrt_pos.mpr
      have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      positivity
    set N : Set (E d) := ⋃ i : Fin d, ({v : E d | v i = ε / c} ∪ {v : E d | v i = -(ε / c)}) with hN
    have hNnull : stdGaussian (E d) N = 0 := by
      refine measure_iUnion_null fun i => ?_
      exact measure_union_null (coord_null i _) (coord_null i _)
    calc stdGaussian (E d) {v | ∀ i, c * |v i| ≤ ε}
        ≤ stdGaussian (E d) ((fun v => c • v) ⁻¹' Aset ε ∪ N) := by
          refine measure_mono ?_
          intro v hv
          by_cases hvN : v ∈ N
          · exact Or.inr hvN
          · left
            right
            intro i
            have h1 : c * |v i| ≤ ε := hv i
            have h2 : |v i| ≠ ε / c := by
              intro h
              apply hvN
              simp only [hN, Set.mem_iUnion]
              refine ⟨i, ?_⟩
              rcases abs_choice (v i) with h3 | h3
              · left; show v i = ε / c; rw [← h3]; exact h
              · right; show v i = -(ε / c); rw [← h, h3]; simp
            have h3 : c * |v i| ≠ ε := by
              intro h; apply h2; field_simp; linarith
            have : (c • v) i = c * v i := by simp
            rw [this, abs_mul, abs_of_pos hcpos]
            exact lt_of_le_of_ne h1 h3
      _ ≤ stdGaussian (E d) ((fun v => c • v) ⁻¹' Aset ε) + stdGaussian (E d) N := measure_union_le _ _
      _ = stdGaussian (E d) ((fun v => c • v) ⁻¹' Aset ε) := by rw [hNnull, add_zero]

lemma meas_K (g : (Fin n → E d × Bool) → E d → Bool)
    (hg : Measurable (fun q : (Fin n → E d × Bool) × E d => g q.1 q.2)) (σ ε : ℝ) :
    Measurable (fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
      Hf g σ ε r.1.1 (Sfun (r.1.2, r.2))) := by
  have hs : Measurable (fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
      Sfun (d := d) (n := n) (r.1.2, r.2)) :=
    Measurable.comp (g := Sfun (d := d) (n := n)) meas_Sfun
      (measurable_fst.snd.prodMk measurable_snd)
  have hp : Measurable (fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
      (r.1.1, Sfun (d := d) (n := n) (r.1.2, r.2))) := measurable_fst.fst.prodMk hs
  exact Measurable.comp (g := fun p : E d × (Fin n → E d × Bool) => Hf g σ ε p.1 p.2)
    (f := fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
      (r.1.1, Sfun (d := d) (n := n) (r.1.2, r.2))) (Hf_meas g hg σ ε) hp

theorem main (d n : ℕ) (g : (Fin n → E d × Bool) → E d → Bool)
    (hg : Measurable (fun q : (Fin n → E d × Bool) × E d => g q.1 q.2))
    (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 ≤ ε) :
    (1 / 2 : ℝ≥0∞) *
        stdGaussian (E d) {v | ∀ i, Real.sqrt (n / (σ ^ 2 + n)) * |v i| ≤ ε} ≤
      expRobErr g σ ε := by
  have hβ := beta_prob
  have hH : Measurable (fun p : E d × (Fin n → E d × Bool) => Hf g σ ε p.1 p.2) :=
    Hf_meas g hg σ ε
  have hX0 : Measurable (X0 (d := d) (n := n) σ) := by unfold X0; fun_prop
  have hT : MeasurableSet (X0 (d := d) (n := n) σ ⁻¹' Aset ε) := hX0 (meas_Aset ε)
  -- per sign vector
  have key : ∀ y : Fin n → Bool, (1 / 2 : ℝ≥0∞) * sampleMarginal d n σ (X0 σ ⁻¹' Aset ε) ≤
      ∫⁻ θ, ∫⁻ z, Hf g σ ε θ (Sfun (y, z)) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ)
        ∂(stdGaussian (E d)) := by
    intro y
    have hF : Measurable (fun q : E d × (Fin n → E d) => Hf g σ ε q.1 (Sfun (y, q.2))) :=
      Measurable.comp (g := fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
        Hf g σ ε r.1.1 (Sfun (r.1.2, r.2)))
        (f := fun q : E d × (Fin n → E d) => ((q.1, y), q.2)) (meas_K g hg σ ε)
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hmain := EqTwo.main d n σ hσ (fun q => Hf g σ ε q.1 (Sfun (y, q.2))) hF
    refine le_of_le_of_eq ?_ hmain.symm
    calc (1 / 2 : ℝ≥0∞) * sampleMarginal d n σ (X0 σ ⁻¹' Aset ε)
        = ∫⁻ z, (X0 σ ⁻¹' Aset ε).indicator (fun _ => (1 / 2 : ℝ≥0∞)) z ∂(sampleMarginal d n σ) :=
          (lintegral_indicator_const hT _).symm
      _ ≤ _ := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ X0 σ ⁻¹' Aset ε
        · rw [Set.indicator_of_mem hz]
          exact post_bound g hg σ ε (X0 σ z) (σ / Real.sqrt (σ ^ 2 + n)) (Sfun (y, z)) hz
        · rw [Set.indicator_of_notMem hz]; exact bot_le
  -- measurability for swapping
  have hG : Measurable (fun p : E d × (Fin n → Bool) =>
      ∫⁻ z, Hf g σ ε p.1 (Sfun (p.2, z)) ∂(Measure.pi fun _ : Fin n => gaussVec p.1 σ)) := by
    have hfun : (fun p : E d × (Fin n → Bool) =>
        ∫⁻ z, Hf g σ ε p.1 (Sfun (p.2, z)) ∂(Measure.pi fun _ : Fin n => gaussVec p.1 σ)) =
        fun p => ∫⁻ ε', Hf g σ ε p.1 (Sfun (p.2, EqTwo.Ψ σ p.1 ε'))
          ∂(Measure.pi fun _ : Fin n => stdGaussian (E d)) := by
      funext p
      have hz : Measurable (fun z : Fin n → E d => Hf g σ ε p.1 (Sfun (p.2, z))) :=
        Measurable.comp (g := fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
          Hf g σ ε r.1.1 (Sfun (r.1.2, r.2))) (f := fun z : Fin n → E d => (p, z))
          (meas_K g hg σ ε) measurable_prodMk_left
      rw [EqTwo.pi_gv, lintegral_map hz (EqTwo.measΨθ σ p.1)]
    rw [hfun]
    have hK2 : Measurable (fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
        Hf g σ ε r.1.1 (Sfun (r.1.2, EqTwo.Ψ σ r.1.1 r.2))) :=
      Measurable.comp (g := fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
          Hf g σ ε r.1.1 (Sfun (r.1.2, r.2)))
        (f := fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
          (r.1, EqTwo.Ψ σ r.1.1 r.2)) (meas_K g hg σ ε)
        (measurable_fst.prodMk ((EqTwo.measΨ σ).comp (measurable_fst.fst.prodMk measurable_snd)))
    exact Measurable.lintegral_prod_right'
      (f := fun r : (E d × (Fin n → Bool)) × (Fin n → E d) =>
        Hf g σ ε r.1.1 (Sfun (r.1.2, EqTwo.Ψ σ r.1.1 r.2))) hK2
  have hstep2 : ∀ θ : E d, ∫⁻ S, Hf g σ ε θ S ∂(Measure.pi fun _ : Fin n => gaussModel θ σ) =
      ∫⁻ y, ∫⁻ z, Hf g σ ε θ (Sfun (y, z)) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ)
        ∂(Measure.pi fun _ : Fin n => beta) := by
    intro θ
    have hHθ : Measurable (fun S : Fin n → E d × Bool => Hf g σ ε θ S) :=
      hH.comp measurable_prodMk_left
    have hc : Measurable (fun a : (Fin n → Bool) × (Fin n → E d) => Hf g σ ε θ (Sfun a)) :=
      Measurable.comp (g := fun S : Fin n → E d × Bool => Hf g σ ε θ S) hHθ meas_Sfun
    rw [pi_model_eq, lintegral_map hHθ meas_Sfun, lintegral_prod _ hc.aemeasurable]
  calc (1 / 2 : ℝ≥0∞) * stdGaussian (E d) {v | ∀ i, Real.sqrt (n / (σ ^ 2 + n)) * |v i| ≤ ε}
      ≤ (1 / 2 : ℝ≥0∞) * sampleMarginal d n σ (X0 σ ⁻¹' Aset ε) :=
        mul_le_mul' le_rfl (law_bound σ ε hσ)
    _ = ∫⁻ _y, (1 / 2 : ℝ≥0∞) * sampleMarginal d n σ (X0 σ ⁻¹' Aset ε)
          ∂(Measure.pi fun _ : Fin n => beta) := by simp
    _ ≤ ∫⁻ y, ∫⁻ θ, ∫⁻ z, Hf g σ ε θ (Sfun (y, z)) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ)
          ∂(stdGaussian (E d)) ∂(Measure.pi fun _ : Fin n => beta) := lintegral_mono key
    _ = ∫⁻ θ, ∫⁻ y, ∫⁻ z, Hf g σ ε θ (Sfun (y, z)) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ)
          ∂(Measure.pi fun _ : Fin n => beta) ∂(stdGaussian (E d)) :=
        (lintegral_lintegral_swap (f := fun (θ : E d) (y : Fin n → Bool) =>
          ∫⁻ z, Hf g σ ε θ (Sfun (y, z)) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ))
          hG.aemeasurable).symm
    _ = ∫⁻ θ, ∫⁻ S, Hf g σ ε θ S ∂(Measure.pi fun _ : Fin n => gaussModel θ σ)
          ∂(stdGaussian (E d)) := by simp_rw [hstep2]
    _ ≤ expRobErr g σ ε := by
        unfold expRobErr
        exact lintegral_mono fun θ => lintegral_mono fun S => Hf_le g hg σ ε hε θ S

end RobustGeneralization.GaussLower.RobLB

open RobustGeneralization.GaussLower in
theorem solution (d n : ℕ)
    (g : (Fin n → E d × Bool) → E d → Bool)
    (hg : Measurable (fun q : (Fin n → E d × Bool) × E d => g q.1 q.2))
    (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 ≤ ε) :
    (1 / 2 : ℝ≥0∞) *
        stdGaussian (E d) {v | ∀ i, Real.sqrt (n / (σ ^ 2 + n)) * |v i| ≤ ε} ≤
      expRobErr g σ ε :=
  RobustGeneralization.GaussLower.RobLB.main d n g hg σ ε hσ hε

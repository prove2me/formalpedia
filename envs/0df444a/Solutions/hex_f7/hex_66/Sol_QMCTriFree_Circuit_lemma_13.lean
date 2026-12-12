-- Prove2me | solution 1 for QMCTriFree.Circuit.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:11:16.570034+00:00
-- url     : https://prove2.me/submissions/17818a69-93f6-4da0-9c98-8d55d21af556

import Mathlib
import Definitions.hex_09.hex_21.Def_QMCTriFree_Circuit_Algorithm
import Theorems.hex_2a.hex_da.Thm_QMCProduct_HalfApprox_lemma_4
noncomputable section
open MeasureTheory ProbabilityTheory
namespace QTri

lemma eval_laws {n : ℕ} {A Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure A} [IsProbabilityMeasure μ]
    {f : Ω → (Fin n → A)} (hf : MeasurePreserving f P (Measure.pi (fun _ => μ))) :
    iIndepFun (fun i ω => f ω i) P := by
  have he (i : Fin n) := (measurePreserving_eval (fun _ : Fin n => μ) i).comp hf
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (he i).measurable.aemeasurable)).mpr
  exact hf.map_eq.trans (congrArg Measure.pi (funext fun i => (he i).map_eq.symm))

abbrev Z (d : ℕ) := Fin 3 → Fin 3 → Fin d → ℝ
def R {d : ℕ} (a : Fin 3) (b : Fin (3*d)) (z : Z d) :=
  z a (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2

variable {d : ℕ}
lemma R_gauss (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let P := Measure.pi (fun _ : Fin 3 => Measure.pi (fun _ : Fin 3 =>
      Measure.pi (fun _ : Fin d => μ)))
    let G := fun z : Fin (3 * (3 * d)) => R (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
    (∀ i, Measurable (G i)) ∧ iIndepFun G P ∧ ∀ i, Measure.map (G i) P = μ := by
  intro P G
  let ν := Measure.pi (fun _ : Fin d => μ)
  let ν' := Measure.pi (fun _ : Fin 3 => ν)
  have h1 (a : Fin 3) : MeasurePreserving (fun z : Z d => z a) P ν' :=
    measurePreserving_eval (fun _ : Fin 3 => ν') a
  have h2 (a b : Fin 3) : MeasurePreserving (fun z : Z d => z a b) P ν :=
    (measurePreserving_eval (fun _ : Fin 3 => ν) b).comp (h1 a)
  have h3 (a b : Fin 3) (c : Fin d) : MeasurePreserving (fun z : Z d => z a b c) P μ :=
    (measurePreserving_eval (fun _ : Fin d => μ) c).comp (h2 a b)
  have hG (i) : MeasurePreserving (G i) P μ := h3 _ _ _
  refine ⟨fun i => (hG i).measurable, ?_, fun i => (hG i).map_eq⟩
  have h12 := iIndepFun_uncurry' (X := fun a b (z : Z d) => z a b) (fun a b => (h2 a b).measurable)
    (eval_laws (MeasurePreserving.id P)) (fun a => eval_laws (h1 a))
  have h123 := iIndepFun_uncurry' (X := fun (p : Fin 3 × Fin 3) c (z : Z d) => z p.1 p.2 c)
    (fun p c => (h3 p.1 p.2 c).measurable) h12 (fun p => eval_laws (h2 p.1 p.2))
  let e : Fin (3 * (3 * d)) ≃ (Fin 3 × Fin 3) × Fin d := finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm)
  exact iIndepFun.precomp e.injective h123

lemma Fcoef :
    (2 / (3:ℝ)) * (Real.Gamma (((3:ℝ)+1)/2) / Real.Gamma ((3:ℝ)/2)) ^ 2 =
    8 / (3 * Real.pi) := by
  rw [show ((3:ℝ)+1)/2 = 1+1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    show (3:ℝ)/2 = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Real.Gamma_one_half_eq, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

end QTri


set_option autoImplicit false
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
/- Pauli string algebra adapted from the Prove2Me submissions by shivm
(3af6021b-be92-4f4a-b2fa-dbbb2a9111c0) and kmehltretter82
(cb0e8ed9-86be-46e8-bddc-ee1478948961), licensed under Apache-2.0. -/
theorem pauli1_zero : pauli1 0 = 1 := by
  simp [pauli1]

theorem pauli1_herm (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.conjTranspose_apply]

theorem kA_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    QAlgorithms.kronAll A * QAlgorithms.kronAll B = QAlgorithms.kronAll (fun q => A q * B q) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem kA_ct {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (QAlgorithms.kronAll A)ᴴ = QAlgorithms.kronAll (fun q => (A q)ᴴ) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem kA_one {n : ℕ} :
    QAlgorithms.kronAll (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y z
  simp [QAlgorithms.kronAll, Matrix.one_apply, Finset.prod_boole, funext_iff]

theorem pauliOp_herm {n : ℕ} (s : PauliString n) : (pauliOp s)ᴴ = pauliOp s := by
  unfold pauliOp
  rw [kA_ct]
  congr 1
  funext q
  exact pauli1_herm _

theorem deg_site {n : ℕ} (a : Fin 4) (i : Fin n) : pauliDegree (siteStr a i) ≤ 2 := by
  unfold pauliDegree
  have hsub : Finset.univ.filter (fun t => siteStr a i t ≠ 0) ⊆ {i} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_singleton]
    by_contra h
    apply ht.2
    simp [siteStr, h]
  calc (Finset.univ.filter (fun t => siteStr a i t ≠ 0)).card ≤ ({i} : Finset (Fin n)).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := by simp

theorem site_prod {n : ℕ} (a : Fin 4) (i j : Fin n) (hij : i ≠ j) :
    (pauliOp (siteStr a i))ᴴ * pauliOp (siteStr a j) = pauliOp (pairStr a i j) := by
  rw [pauliOp_herm]
  unfold pauliOp
  rw [kA_mul]
  congr 1
  funext q
  simp only [siteStr, pairStr]
  by_cases hqi : q = i
  · have hqj : q ≠ j := fun h => hij (hqi.symm.trans h)
    rw [if_pos hqi, if_neg hqj, if_pos (Or.inl hqi), pauli1_zero, mul_one]
  · by_cases hqj : q = j
    · rw [if_neg hqi, if_pos hqj, if_pos (Or.inr hqj), pauli1_zero, one_mul]
    · rw [if_neg hqi, if_neg hqj, if_neg (fun h : q = i ∨ q = j => h.elim hqi hqj), pauli1_zero,
        mul_one]
private lemma idStr_deg {n : ℕ} : pauliDegree (idStr n) ≤ 2 := by
  simp [pauliDegree, idStr]

private lemma pairStr_deg {n : ℕ} (a : Fin 4) (i j : Fin n) : pauliDegree (pairStr a i j) ≤ 2 := by
  unfold pauliDegree pairStr
  have hsub : (Finset.univ.filter fun t : Fin n => (if t = i ∨ t = j then a else 0) ≠ 0) ⊆
      ({i, j} : Finset (Fin n)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    simp [h.1, h.2] at ht
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)


variable {n d : ℕ} {M : Matrix (P2 n) (P2 n) ℝ}
    {W : Fin n → Fin 3 → Fin d → ℝ}

lemma entry_site (hM : IsFeasible M) (a : Fin 4) (i j : Fin n) (hij : i ≠ j) :
    entry M (siteStr a i) (siteStr a j) = entry M (idStr n) (pairStr a i j) := by
  simp only [entry, deg_site, pairStr_deg, idStr_deg, ↓reduceDIte]
  apply hM.2.1
  have he : pauliOp (idStr n) = 1 := by simp [pauliOp, idStr, pauli1_zero, kA_one]
  exact (site_prod a i j hij).trans (by simp [he])

lemma entry_diag (hM : IsFeasible M) (a : Fin 4) (i : Fin n) :
    entry M (siteStr a i) (siteStr a i) = 1 := by
  simp only [entry, deg_site, ↓reduceDIte]
  exact hM.2.2.2.2 _

def raw (W : Fin n → Fin 3 → Fin d → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin (3*d)) :=
  WithLp.toLp 2 (fun b => W i (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2)

lemma raw_inner (hW : IsGramOfBlock M W) (i j : Fin n) :
    inner ℝ (raw W i) (raw W j) =
      ∑ σ : Fin 3, entry M (siteStr σ.succ i) (siteStr σ.succ j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := d)), Fintype.sum_prod_type]
  simp only [raw, Pi.star_apply, star_trivial, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simpa only [mul_comm] using hW i j σ σ

lemma raw_norm (hM : IsFeasible M) (hW : IsGramOfBlock M W) (i : Fin n) :
    ‖raw W i‖ = Real.sqrt 3 := by
  have hh := raw_inner hW i i
  rw [real_inner_self_eq_norm_sq] at hh
  simp [entry_diag hM] at hh
  exact (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp
    (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), hh])

lemma unit_norm (hM : IsFeasible M) (hW : IsGramOfBlock M W) (i : Fin n) :
    ‖unitVec (raw W i)‖ = 1 := by
  rw [unitVec, norm_smul, raw_norm hM hW, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (by positivity)]

lemma unit_inner (hM : IsFeasible M) (hW : IsGramOfBlock M W)
    (i j : Fin n) (hij : i ≠ j) :
    inner ℝ (unitVec (raw W i)) (unitVec (raw W j)) = -(1+2*xval M i j)/3 := by
  rw [unitVec, unitVec, real_inner_smul_left, inner_smul_right,
    raw_norm hM hW, raw_norm hM hW, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num),
    raw_inner hW, Fin.sum_univ_three]
  simp only [entry_site hM _ i j hij, xval, Fin.succ_zero_eq_one]
  change (3:ℝ)⁻¹ * (entry M (idStr n) (pairStr 1 i j) +
      entry M (idStr n) (pairStr 2 i j) + entry M (idStr n) (pairStr 3 i j)) = _
  ring

end QTri


set_option autoImplicit false
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
variable {n d : ℕ} {M : Matrix (P2 n) (P2 n) ℝ}
    {W : Fin n → Fin 3 → Fin d → ℝ}

lemma scale_unit {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) (hr : 0 < r) :
    unitVec (r • x) = unitVec x := by
  unfold unitVec
  rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne',
    mul_one]

def proj (W : Fin n → Fin 3 → Fin d → ℝ) (z : Z d) (i : Fin n) (a : Fin 3) :=
  ∑ σ, ∑ c, z a σ c * W i σ c

lemma project (hM : IsFeasible M) (hW : IsGramOfBlock M W) (z : Z d) (i : Fin n) :
    gaussianProject R z (unitVec (raw W i)) =
      (Real.sqrt 3)⁻¹ • (WithLp.toLp 2 (proj W z i) : EuclideanSpace ℝ (Fin 3)) := by
  ext a
  rw [unitVec, raw_norm hM hW]
  change (∑ b, R a b z * ((Real.sqrt 3)⁻¹ * raw W i b)) = (Real.sqrt 3)⁻¹ * proj W z i a
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := d)), Fintype.sum_prod_type]
  simp only [R, raw, WithLp.ofLp_toLp, Equiv.symm_apply_apply, proj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ => by ring

lemma gp_dot (hM : IsFeasible M) (hW : IsGramOfBlock M W) (z : Z d) (i j : Fin n) :
    gpBloch W z i ⬝ᵥ gpBloch W z j =
    inner ℝ (unitVec (gaussianProject R z (unitVec (raw W i))))
      (unitVec (gaussianProject R z (unitVec (raw W j)))) := by
  rw [project hM hW, project hM hW, scale_unit _ _ (by positivity), scale_unit _ _ (by positivity),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial, unitVec, EuclideanSpace.norm_eq, Real.norm_eq_abs,
    sq_abs, WithLp.ofLp_smul]
  simp only [gpBloch, QMCTriFree.Circuit.normalize, dotProduct, sq, proj, Pi.smul_apply]

lemma uv_le {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ‖unitVec x‖ ≤ 1 := by
  rw [unitVec, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)).le

instance instGaussVec (k : ℕ) : IsProbabilityMeasure (gaussVec k) := by
  unfold gaussVec
  infer_instance
instance instGaussZ (k : ℕ) : IsProbabilityMeasure (gaussZ k) := by
  unfold gaussZ
  infer_instance

lemma dot_int (hM : IsFeasible M) (hW : IsGramOfBlock M W) (i j : Fin n) :
    Integrable (fun z => gpBloch W z i ⬝ᵥ gpBloch W z j) (gaussZ d) := by
  apply Integrable.mono' (integrable_const (1:ℝ)) (Measurable.aestronglyMeasurable _)
  · exact Filter.Eventually.of_forall fun z => by
      rw [gp_dot hM hW]
      exact (norm_inner_le_norm _ _).trans (mul_le_one₀ (uv_le _) (norm_nonneg _) (uv_le _))
  · unfold gpBloch QMCTriFree.Circuit.normalize dotProduct
    fun_prop

lemma gp_formula (hM : IsFeasible M) (hW : IsGramOfBlock M W) (i j : Fin n) (hij : i ≠ j) :
    (∫ z, Eij (gpBloch W z) i j ∂(gaussZ d)) = fGP (xval M i j) := by
  have he : (∫ z, gpBloch W z i ⬝ᵥ gpBloch W z j ∂(gaussZ d)) =
      F 3 (-(1+2*xval M i j)/3) := by
    simp_rw [gp_dot hM hW]
    rw [← unit_inner hM hW i j hij]
    exact lemma_4 (by decide) _ _ (unit_norm hM hW i) (unit_norm hM hW j)
      _ _ (R_gauss (d := d) (gaussianReal 0 1))
  unfold Eij
  rw [integral_const_mul, integral_sub (integrable_const _) (dot_int hM hW _ _), he]
  simp only [integral_const, probReal_univ, one_smul, F, fGP, Nat.cast_ofNat,
    Fcoef, show (3:ℝ)/2+1 = 5/2 by norm_num]
  ring
end QTri

theorem solution {n D : ℕ} (M : Matrix (P2 n) (P2 n) ℝ) (hM : IsFeasible M)
    (W : Fin n → Fin 3 → Fin D → ℝ) (hW : IsGramOfBlock M W) (i j : Fin n) (hij : i ≠ j) :
    fGP (xval M i j) ≤ ∫ Z, Eij (gpBloch W Z) i j ∂(gaussZ D) :=
  (QTri.gp_formula hM hW i j hij).ge

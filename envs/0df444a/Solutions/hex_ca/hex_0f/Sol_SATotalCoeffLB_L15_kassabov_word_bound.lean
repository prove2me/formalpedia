-- Prove2me | solution 1 for SATotalCoeffLB.L15.kassabov_word_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:15:57.793764+00:00
-- url     : https://prove2.me/submissions/a38f050a-ff63-4fec-aaee-c324d98f824a

import Mathlib
import Theorems.hex_e0.hex_33.Thm_DepthOneQExp_theorem_2_11
import Theorems.hex_e1.hex_5d.Thm_DepthOneQExp_lemma_2_4
import Theorems.hex_ed.hex_36.Thm_DepthOneQExp_lemma_2_12
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
namespace KWB
lemma sigma_sq (s : ℕ) (i : Fin 14) : DepthOneQExp.sigma s i * DepthOneQExp.sigma s i = 1 := by
  apply Subtype.ext
  fin_cases i <;>
    simp only [DepthOneQExp.sigma, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] <;>
    exact DepthOneQExp.blockElem_mul_self s (by decide) _
variable {G : Type} [Group G] [Fintype G]
noncomputable def piG (g : G) : Equiv.Perm (Fin (Fintype.card G)) :=
  (Fintype.equivFin G).symm.trans ((Equiv.mulRight g).trans (Fintype.equivFin G))
lemma piG_apply (g : G) (i : Fin (Fintype.card G)) :
    piG g i = Fintype.equivFin G ((Fintype.equivFin G).symm i * g) := rfl
lemma piG_mul (g h : G) : piG (g * h) = piG h * piG g := by
  ext i; simp [piG_apply, Equiv.Perm.mul_apply, mul_assoc]
lemma piG_one : piG (1 : G) = 1 := by
  ext i; simp [piG_apply]
noncomputable def regMat (g : G) : Matrix (Fin (Fintype.card G)) (Fin (Fintype.card G)) ℂ :=
  (piG g).permMatrix ℂ
lemma regMat_mem (g : G) : regMat g ∈ Matrix.unitaryGroup (Fin (Fintype.card G)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp [regMat, Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]
noncomputable def regHom : G →* Matrix.unitaryGroup (Fin (Fintype.card G)) ℂ where
  toFun g := ⟨regMat g, regMat_mem g⟩
  map_one' := Subtype.ext (by
    show regMat (1 : G) = 1
    rw [regMat, piG_one, Matrix.permMatrix_one])
  map_mul' g h := Subtype.ext (by
    show regMat (g * h) = regMat g * regMat h
    rw [regMat, regMat, regMat, piG_mul, Matrix.permMatrix_mul])
noncomputable def regRep [TopologicalSpace G] [DiscreteTopology G] : ConstGapCircuits.UnitaryRep G :=
  ⟨Fintype.card G, regHom, continuous_of_discreteTopology⟩
lemma regMat_mulVec (g : G) (v : Fin (Fintype.card G) → ℂ) :
    regMat g *ᵥ v = fun i => v (Fintype.equivFin G ((Fintype.equivFin G).symm i * g)) := by
  rw [regMat, Matrix.permMatrix_mulVec]; rfl
noncomputable def vec (f : G → ℝ) : EuclideanSpace ℂ (Fin (Fintype.card G)) :=
  WithLp.toLp 2 (fun i => ((f ((Fintype.equivFin G).symm i) : ℝ) : ℂ))
lemma norm_vec_sq (f : G → ℝ) : ‖vec f‖ ^ 2 = ∑ x, f x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vec]
  rw [← (Fintype.equivFin G).symm.sum_comp (fun x => f x ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.norm_real, sq_abs]
lemma inner_regMat (f : G → ℝ) (g : G) :
    ⟪vec f, Matrix.toEuclideanCLM (𝕜 := ℂ) (regMat g) (vec f)⟫_ℂ =
      ((∑ x, f x * f (x * g) : ℝ) : ℂ) := by
  simp only [vec, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, regMat_mulVec,
    dotProduct, Equiv.symm_apply_apply]
  push_cast
  rw [← (Fintype.equivFin G).symm.sum_comp (fun x => (f x : ℂ) * (f (x * g) : ℂ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_ofReal, mul_comm]
lemma proj_vec [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (f : G → ℝ) (hf : ∑ x, f x = 0) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (ConstGapCircuits.invariantProjector (regRep (G := G))) (vec f) = 0 := by
  have hc : ∀ g : G, (ConstGapCircuits.haarProbability (G := G)).real {g} =
      (ConstGapCircuits.haarProbability (G := G)).real {1} := by
    intro g
    simp only [MeasureTheory.measureReal_def]
    congr 1
    unfold ConstGapCircuits.haarProbability
    have := MeasureTheory.measure_preimage_mul (MeasureTheory.Measure.haarMeasure
      (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G)) g {g}
    rw [← this]
    congr 1
    ext x; simp
  have hP : (ConstGapCircuits.invariantProjector (regRep (G := G)) :
      Matrix (Fin (Fintype.card G)) (Fin (Fintype.card G)) ℂ) =
      (((ConstGapCircuits.haarProbability (G := G)).real {1} : ℝ) : ℂ) • ∑ g, regMat g := by
    unfold ConstGapCircuits.invariantProjector ConstGapCircuits.moment
    rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    simp only [hc]
    rw [← Finset.smul_sum, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  change Matrix.toEuclideanCLM (n := Fin (Fintype.card G)) (𝕜 := ℂ)
      (ConstGapCircuits.invariantProjector (regRep (G := G)) :
      Matrix (Fin (Fintype.card G)) (Fin (Fintype.card G)) ℂ) (vec f) =
      (0 : EuclideanSpace ℂ (Fin (Fintype.card G)))
  rw [hP]
  apply (WithLp.ofLp_injective 2)
  rw [Matrix.ofLp_toEuclideanCLM]
  ext i
  simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, regMat_mulVec, vec, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, Equiv.symm_apply_apply]
  have := Equiv.sum_comp (Equiv.mulLeft ((Fintype.equivFin G).symm i)) (fun x => ((f x : ℝ) : ℂ))
  simp only [Equiv.coe_mulLeft] at this
  rw [this, ← Complex.ofReal_sum, hf]; simp
lemma inner_comb (f : G → ℝ) (S : Fin 14 → G) :
    RCLike.re ⟪vec f, Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((1 / 14 : ℂ) • ∑ i, regMat (S i)) (vec f)⟫_ℂ =
      (1 / 14) * ∑ i, ∑ x, f x * f (x * S i) := by
  rw [map_smul, map_sum, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    inner_smul_right, inner_sum]
  simp only [inner_regMat]
  rw [← Complex.ofReal_sum]
  have : (1 / 14 : ℂ) = ((1 / 14 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _
lemma quad_upper [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (S : Fin 14 → G) (hS : ∀ i, S i * S i = 1)
    (f : G → ℝ) (hf : ∑ x, f x = 0) :
    (1 / 14) * ∑ i, ∑ x, f x * f (x * S i) ≤
      (1 - DepthOneQExp.kazhdan G S ^ 2 / (2 * 14)) * ∑ x, f x ^ 2 := by
  have hS' : ∃ σ : Fin 14 ≃ Fin 14, ∀ i, S (σ i) = (S i)⁻¹ :=
    ⟨Equiv.refl _, fun i => (eq_inv_of_mul_eq_one_left (hS i))⟩
  have h := (DepthOneQExp.lemma_2_4 S hS' (regRep (G := G))).1 (by simp) (vec f)
  change RCLike.re ⟪vec f, Matrix.toEuclideanCLM (n := Fin (Fintype.card G)) (𝕜 := ℂ)
      ((1 / (Fintype.card (Fin 14) : ℂ)) • ∑ i, regMat (S i) -
        (show Matrix (Fin (Fintype.card G)) (Fin (Fintype.card G)) ℂ from
          ConstGapCircuits.invariantProjector (regRep (G := G)))) (vec f)⟫_ℂ ≤
      (1 - DepthOneQExp.kazhdan G S ^ 2 / (2 * Fintype.card (Fin 14))) * ‖vec f‖ ^ 2 at h
  rw [map_sub, ContinuousLinearMap.sub_apply] at h
  have hp := proj_vec f hf
  change Matrix.toEuclideanCLM (n := Fin (Fintype.card G)) (𝕜 := ℂ)
      (show Matrix (Fin (Fintype.card G)) (Fin (Fintype.card G)) ℂ from
        ConstGapCircuits.invariantProjector (regRep (G := G))) (vec f) =
      (0 : EuclideanSpace ℂ (Fin (Fintype.card G))) at hp
  rw [hp, sub_zero, norm_vec_sq] at h
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  rw [← inner_comb]
  convert h using 3
lemma quad_lower (s : ℕ) (hs : 1 ≤ s) (f : Matrix.SpecialLinearGroup (Fin (3 * s)) (ZMod 2) → ℝ) :
    (-1 + 1 / 63 : ℝ) * ∑ x, f x ^ 2 ≤
      (1 / 14) * ∑ i, ∑ x, f x * f (x * DepthOneQExp.sigma s i) := by
  have h := DepthOneQExp.lemma_2_12 s hs regRep (vec f)
  change (-1 + 1 / 63 : ℝ) * ‖vec f‖ ^ 2 ≤
      RCLike.re ⟪vec f, Matrix.toEuclideanCLM (n := Fin (Fintype.card _)) (𝕜 := ℂ)
        ((1 / 14 : ℂ) • ∑ i : Fin 14, regMat (DepthOneQExp.sigma s i)) (vec f)⟫_ℂ at h
  rw [norm_vec_sq, inner_comb] at h
  exact h
end KWB
namespace KWB2
variable {G : Type} [Fintype G]
def Tav (op : Fin 14 → Equiv.Perm G) (f : G → ℝ) : G → ℝ := fun x => ∑ i, f (op i x)
def B (op : Fin 14 → Equiv.Perm G) (f g : G → ℝ) : ℝ := ∑ x, ∑ i, f x * g (op i x)
lemma Top_mean (op : Fin 14 → Equiv.Perm G) (f : G → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, Tav op f x = 0 := by
  unfold Tav
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Equiv.sum_comp (op i) f, hf]
lemma B_symm (op : Fin 14 → Equiv.Perm G) (hop : ∀ i x, op i (op i x) = x) (f g : G → ℝ) :
    B op f g = B op g f := by
  unfold B
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => g x * f (op i x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (op i) (fun x => f x * g (op i x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hop, mul_comm]
lemma B_comb (op : Fin 14 → Equiv.Perm G) (f g : G → ℝ) (a b : ℝ) :
    B op (fun x => a * f x + b * g x) (fun x => a * f x + b * g x) =
      a ^ 2 * B op f f + a * b * (B op f g + B op g f) + b ^ 2 * B op g g := by
  unfold B
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  ring
lemma N_comb (f g : G → ℝ) (a b : ℝ) :
    ∑ x, (a * f x + b * g x) ^ 2 =
      a ^ 2 * ∑ x, f x ^ 2 + 2 * a * b * ∑ x, f x * g x + b ^ 2 * ∑ x, g x ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring
lemma B_Top (op : Fin 14 → Equiv.Perm G) (f g : G → ℝ) :
    B op f g = ∑ x, f x * Tav op g x := by
  unfold B Tav
  simp only [Finset.mul_sum]
lemma Top_norm (op : Fin 14 → Equiv.Perm G) (hop : ∀ i x, op i (op i x) = x) (c : ℝ) (hc : 0 < c)
    (hq : ∀ f : G → ℝ, ∑ x, f x = 0 → |B op f f| ≤ c * ∑ x, f x ^ 2)
    (f : G → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, Tav op f x ^ 2 ≤ c ^ 2 * ∑ x, f x ^ 2 := by
  set g := Tav op f with hg
  have hgm : ∑ x, g x = 0 := Top_mean op f hf
  have hBgf : B op g f = ∑ x, g x ^ 2 := by
    rw [B_Top]; simp only [hg, sq]
  have hBfg : B op f g = ∑ x, g x ^ 2 := by rw [B_symm op hop]; exact hBgf
  have hm : ∀ b : ℝ, ∑ x, (c * f x + b * g x) = 0 := by
    intro b; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf, hgm]; ring
  have h1 := hq _ (hm 1)
  have h2 := hq _ (hm (-1))
  rw [B_comb] at h1 h2
  rw [N_comb] at h1 h2
  rw [hBfg, hBgf] at h1 h2
  have hS : 0 ≤ ∑ x, g x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hF : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have a1 := le_abs_self (c ^ 2 * B op f f + c * 1 * (∑ x, g x ^ 2 + ∑ x, g x ^ 2) + 1 ^ 2 * B op g g)
  have a2 := neg_abs_le (c ^ 2 * B op f f + c * (-1) * (∑ x, g x ^ 2 + ∑ x, g x ^ 2) + (-1) ^ 2 * B op g g)
  have : 4 * c * ∑ x, g x ^ 2 ≤ 2 * c * (c ^ 2 * ∑ x, f x ^ 2 + ∑ x, g x ^ 2) := by nlinarith
  have h3 : c * (∑ x, g x ^ 2) ≤ c * (c ^ 2 * ∑ x, f x ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h3 hc
lemma iter_mean (op : Fin 14 → Equiv.Perm G) (k : ℕ) (f : G → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, (Tav op)^[k] f x = 0 := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact Top_mean op _ ih
lemma iter_norm (op : Fin 14 → Equiv.Perm G) (hop : ∀ i x, op i (op i x) = x) (c : ℝ) (hc : 0 < c)
    (hq : ∀ f : G → ℝ, ∑ x, f x = 0 → |B op f f| ≤ c * ∑ x, f x ^ 2)
    (k : ℕ) (f : G → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, (Tav op)^[k] f x ^ 2 ≤ (c ^ k) ^ 2 * ∑ x, f x ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (Top_norm op hop c hc hq _ (iter_mean op k f hf)).trans ?_
    calc c ^ 2 * ∑ x, (Tav op)^[k] f x ^ 2 ≤ c ^ 2 * ((c ^ k) ^ 2 * ∑ x, f x ^ 2) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg c)
      _ = (c ^ (k + 1)) ^ 2 * ∑ x, f x ^ 2 := by ring
lemma iter_bound (op : Fin 14 → Equiv.Perm G) (hop : ∀ i x, op i (op i x) = x) (c : ℝ) (hc : 0 < c)
    (hq : ∀ f : G → ℝ, ∑ x, f x = 0 → |B op f f| ≤ c * ∑ x, f x ^ 2)
    (k : ℕ) (u v : G → ℝ) (hv : ∑ x, v x = 0) :
    |∑ x, u x * (Tav op)^[k] v x| ≤ c ^ k * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u ((Tav op)^[k] v)
  have hn := iter_norm op hop c hc hq k v hv
  have hu : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h2 : (∑ x, u x * (Tav op)^[k] v x) ^ 2 ≤ (∑ x, u x ^ 2) * ((c ^ k) ^ 2 * ∑ x, v x ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left hn hu)
  refine (Real.abs_le_sqrt h2).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hu, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc.le _)]
  ring
end KWB2
namespace KWB3
open KWB KWB2
abbrev SL (s : ℕ) := Matrix.SpecialLinearGroup (Fin (3 * s)) (ZMod 2)
def opR (s : ℕ) : Fin 14 → Equiv.Perm (SL s) := fun i => Equiv.mulRight (DepthOneQExp.sigma s i)
def opL (s : ℕ) : Fin 14 → Equiv.Perm (SL s) := fun i => Equiv.mulLeft (DepthOneQExp.sigma s i)
lemma opR_inv (s : ℕ) (i : Fin 14) (x : SL s) : opR s i (opR s i x) = x := by
  simp [opR, mul_assoc, sigma_sq]
lemma opL_inv (s : ℕ) (i : Fin 14) (x : SL s) : opL s i (opL s i x) = x := by
  simp [opL, ← mul_assoc, sigma_sq]
lemma iterR (s k : ℕ) (f : SL s → ℝ) (x : SL s) :
    (Tav (opR s))^[k] f x =
      ∑ w : Fin k → Fin 14, f (x * (List.ofFn fun i => DepthOneQExp.sigma s (w i)).prod) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [Tav, ih]
    rw [← (Fin.consEquiv fun _ => Fin 14).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ, opR, mul_assoc]
lemma iterL (s k : ℕ) (f : SL s → ℝ) (x : SL s) :
    (Tav (opL s))^[k] f x =
      ∑ w : Fin k → Fin 14, f ((List.ofFn fun i => DepthOneQExp.sigma s (w i)).prod * x) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [Tav]
    rw [← (Fin.consEquiv fun _ => Fin 14).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ, opL, mul_assoc]
noncomputable def γ0 : ℝ := 1 / 4480000
lemma quadR (s : ℕ) (hs : 1 ≤ s) (f : SL s → ℝ) (hf : ∑ x, f x = 0) :
    |B (opR s) f f| ≤ 14 * (1 - γ0) * ∑ x, f x ^ 2 := by
  let _ : MeasurableSpace (SL s) := borel _
  have _ : BorelSpace (SL s) := ⟨rfl⟩
  have hup := quad_upper (DepthOneQExp.sigma s) (sigma_sq s) f hf
  have hlo := quad_lower s hs f
  have hK := DepthOneQExp.theorem_2_11 s hs
  have hB : B (opR s) f f = ∑ i, ∑ x, f x * f (x * DepthOneQExp.sigma s i) := by
    unfold B; rw [Finset.sum_comm]; rfl
  rw [hB]
  have hF : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hK2 : (1 / 160000 : ℝ) ≤ DepthOneQExp.kazhdan (SL s) (DepthOneQExp.sigma s) ^ 2 := by
    nlinarith
  have h1 : (1 - DepthOneQExp.kazhdan (SL s) (DepthOneQExp.sigma s) ^ 2 / (2 * 14)) * ∑ x, f x ^ 2
      ≤ (1 - γ0) * ∑ x, f x ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hF
    unfold γ0; linarith
  have h2 : -(1 - γ0) * ∑ x, f x ^ 2 ≤ (-1 + 1 / 63 : ℝ) * ∑ x, f x ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hF
    unfold γ0; norm_num
  rw [abs_le]; constructor <;> nlinarith
lemma quadL (s : ℕ) (hs : 1 ≤ s) (f : SL s → ℝ) (hf : ∑ x, f x = 0) :
    |B (opL s) f f| ≤ 14 * (1 - γ0) * ∑ x, f x ^ 2 := by
  have hf' : ∑ x, (fun y => f y⁻¹) x = 0 := by
    have := Equiv.sum_comp (Equiv.inv (SL s)) f
    simp only [Equiv.inv_apply] at this
    simpa using this.trans hf
  have h := quadR s hs (fun y => f y⁻¹) hf'
  have e1 : B (opR s) (fun y => f y⁻¹) (fun y => f y⁻¹) = B (opL s) f f := by
    unfold B
    have := Equiv.sum_comp (Equiv.inv (SL s)) (fun x => ∑ i, f x * f ((opL s i) x))
    simp only [Equiv.inv_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
    have : (y * DepthOneQExp.sigma s i)⁻¹ = DepthOneQExp.sigma s i * y⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (sigma_sq s i)]
    simp [opR, opL, this]
  have e2 : ∑ x, (fun y => f y⁻¹) x ^ 2 = ∑ x, f x ^ 2 := by
    have := Equiv.sum_comp (Equiv.inv (SL s)) (fun x => f x ^ 2)
    simpa using this
  rw [e1, e2] at h; exact h
end KWB3
open KWB KWB2 KWB3 in
theorem solution :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ s : ℕ, 1 ≤ s → ∀ k : ℕ,
      ∀ u v : Matrix.SpecialLinearGroup (Fin (3 * s)) (ZMod 2) → ℝ,
        ∑ g, u g = 0 → ∑ g, v g = 0 →
        |∑ g, ∑ w : Fin k → Fin 14,
            u g * v ((List.ofFn fun i => DepthOneQExp.sigma s (w i)).prod * g)| ≤
          (14 : ℝ) ^ k * (1 - γ) ^ k * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2) ∧
        |∑ g, ∑ w : Fin k → Fin 14,
            u g * v (g * (List.ofFn fun i => DepthOneQExp.sigma s (w i)).prod)| ≤
          (14 : ℝ) ^ k * (1 - γ) ^ k * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2) := by
  refine ⟨γ0, by unfold γ0; norm_num, by unfold γ0; norm_num, fun s hs k u v _ hv => ?_⟩
  have hc : (0 : ℝ) < 14 * (1 - γ0) := by unfold γ0; norm_num
  have hpow : (14 : ℝ) ^ k * (1 - γ0) ^ k = (14 * (1 - γ0)) ^ k := by rw [mul_pow]
  rw [hpow]
  constructor
  · have h := iter_bound (opL s) (opL_inv s) _ hc (quadL s hs) k u v hv
    simp only [iterL, Finset.mul_sum] at h
    exact h
  · have h := iter_bound (opR s) (opR_inv s) _ hc (quadR s hs) k u v hv
    simp only [iterR, Finset.mul_sum] at h
    exact h

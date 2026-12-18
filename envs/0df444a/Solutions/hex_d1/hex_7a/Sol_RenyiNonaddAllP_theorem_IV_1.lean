-- Prove2me | solution 1 for RenyiNonaddAllP.theorem_IV_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:45:52.797087+00:00
-- url     : https://prove2.me/submissions/4a4f0995-0324-494c-b234-e698b5ce39e5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate
import Theorems.hex_81.hex_67.Thm_RenyiNonaddAllP_proposition_A_3

open RenyiNonaddAllP Matrix MeasureTheory Filter Topology
open scoped Kronecker ComplexOrder

namespace IV1Aux

lemma hermFun_herm {m : Type*} [Fintype m] [DecidableEq m] (f : ℝ → ℝ) (X : Matrix m m ℂ) :
    (SuperaddPerm.hermFun f X).IsHermitian := by
  unfold SuperaddPerm.hermFun
  split_ifs with h
  · rw [← h.cfc_eq]; exact cfc_predicate f X
  · exact isHermitian_zero

lemma normChoi_herm {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (A × B) (A × B) ℂ) (hP : P.IsHermitian) : (normChoi P).IsHermitian := by
  unfold normChoi
  set R := invSqrt (SuperaddPerm.ptrace2 P)
  have hR : R.IsHermitian := hermFun_herm _ _
  have hRI : (R ⊗ₖ (1 : Matrix B B ℂ))ᴴ = R ⊗ₖ (1 : Matrix B B ℂ) := by
    rw [conjTranspose_kronecker, hR.eq, conjTranspose_one]
  have := isHermitian_conjTranspose_mul_mul (R ⊗ₖ (1 : Matrix B B ℂ)) hP
  rwa [hRI] at this

lemma projChannel_single {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (A × B) (A × B) ℂ) (a b : A) (i j : B) :
    projChannel P (Matrix.single a b 1) i j = normChoi P (a, i) (b, j) := by
  unfold projChannel normChoi QFairEx.ptraceLeft
  set R := invSqrt (SuperaddPerm.ptrace2 P)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.transpose_apply, Matrix.single_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h1 : ∀ x1 x, (∑ x2, (∑ x3, if a = x2 ∧ b = x3 then R x1 x3 else 0) * R x2 x) = R x1 b * R a x := by
    intro x1 x
    have h2 : ∀ x2, (∑ x3, if a = x2 ∧ b = x3 then R x1 x3 else 0) = if a = x2 then R x1 b else 0 := by
      intro x2
      by_cases h : a = x2
      · simp [h]
      · simp [h]
    simp only [h2, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [h1]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring


lemma conjChan_single {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (A × B) (A × B) ℂ) (a b : A) (p q : B) :
    conjChan (projChannel P) (Matrix.single a b 1) p q = star (normChoi P (a, p) (b, q)) := by
  unfold conjChan
  have hs : SuperaddPerm.conjMat (Matrix.single a b (1 : ℂ)) = Matrix.single a b 1 := by
    ext x y
    unfold SuperaddPerm.conjMat
    rw [Matrix.map_apply]
    by_cases h : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [Matrix.single_apply, if_neg h]; simp
  rw [hs]
  unfold SuperaddPerm.conjMat
  rw [Matrix.map_apply, projChannel_single]
  rfl

lemma sum2_ite {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (G : α → α → ℂ) :
    ∑ x, ∑ y, (if a = x then if b = y then G x y else 0 else 0) = G a b := by
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

lemma choi {n k : ℕ} (P : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) (hP : P.IsHermitian) (i p j q : Fin k) :
    QFairEx.kronMap (projChannel P) (conjChan (projChannel P)) (SuperaddPerm.maxEnt (Fin n)) (i, p) (j, q) =
      ((n : ℂ))⁻¹ * (block (normChoi P) i j * block (normChoi P) q p).trace := by
  have hJ := normChoi_herm P hP
  unfold QFairEx.kronMap
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  unfold SuperaddPerm.maxEnt
  simp only [Fintype.card_fin, ite_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [projChannel_single, conjChan_single]
  rw [Matrix.trace, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  simp only [Matrix.diag, Matrix.mul_apply, block, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [sum2_ite a b (fun x x_1 => (↑n)⁻¹ * (normChoi P (a, i) (b, j) * star (normChoi P (x, p) (x_1, q))))]
  rw [hJ.apply (b, q) (a, p)]


lemma euc_norm_le_sum {m : Type*} [Fintype m] (y : EuclideanSpace ℂ m) : ‖y‖ ≤ ∑ i, ‖y i‖ := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖y i‖ ^ 2) ≤ Real.sqrt ((∑ i, ‖y i‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _))
    _ = ∑ i, ‖y i‖ := Real.sqrt_sq (Finset.sum_nonneg (fun i _ => norm_nonneg _))

lemma opNorm_le_sum {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    SuperaddPerm.opNorm A ≤ ∑ i, ∑ j, ‖A i j‖ := by
  unfold SuperaddPerm.opNorm
  apply ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _)))
  intro x
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ≤ ∑ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A x) i‖ :=
        euc_norm_le_sum _
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖x‖ := by
        apply Finset.sum_le_sum; intro i _
        have e : (Matrix.toEuclideanCLM (𝕜 := ℂ) A x) i = ∑ j, A i j * x j := by
          show (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℂ) A x)) i = _
          rw [Matrix.ofLp_toEuclideanCLM]
          rfl
        rw [e]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
    _ = (∑ i, ∑ j, ‖A i j‖) * ‖x‖ := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]


lemma Zkt_entry (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht1 : 1 / (k : ℝ) ^ 2 < t) (ht2 : t < 1) (i p j q : Fin k) :
    Zkt k t (i, p) (j, q) = -((c0 k t : ℝ) : ℂ) * (if i = j ∧ p = q then 1 else 0)
      - ((c1 k t : ℝ) : ℂ) * (if i = p ∧ j = q then 1 else 0) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ht0 : 0 < t := lt_trans (by positivity) ht1
  have hD : 0 < (k : ℝ) ^ 4 * t - 2 * (k : ℝ) ^ 2 * t + 1 := by
    nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 1), mul_nonneg ht0.le (sq_nonneg ((k : ℝ) ^ 2 - 1))]
  have hr1 : rkt k t / (k : ℝ) = -c1 k t := by
    unfold rkt c1; field_simp; try ring
  have hr0 : (1 - rkt k t) / (k : ℝ) ^ 2 = -c0 k t := by
    unfold c0 rkt c1; field_simp; try ring
  have hme : SuperaddPerm.maxEnt (Fin k) (i, p) (j, q) = if i = p ∧ j = q then ((k : ℂ))⁻¹ else 0 := by
    simp [SuperaddPerm.maxEnt]
  unfold Zkt
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, hme]
  have e1 : ((rkt k t : ℝ) : ℂ) * ((k : ℂ))⁻¹ = -((c1 k t : ℝ) : ℂ) := by
    have : ((c1 k t : ℝ) : ℂ) = -((rkt k t / k : ℝ) : ℂ) := by rw [hr1]; push_cast; ring
    rw [this]; push_cast; ring
  have e0 : ((((1 - rkt k t) / (k : ℝ) ^ 2 : ℝ)) : ℂ) = -((c0 k t : ℝ) : ℂ) := by
    rw [hr0]; push_cast; ring
  rw [e0]
  split_ifs <;> simp only [mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub] <;>
    first | exact e1 | ring1 | (rw [e1]; ring1)


lemma ae_herm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) (t : ℝ) (M : HaarProjSeq Ω μ k t) :
    ∀ᵐ ω ∂μ, ∀ n, (M.P n ω).IsHermitian := by
  rw [ae_all_iff]; intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Filter.Eventually.of_forall (fun ω => by ext a; exact a.1.elim0)
  · obtain ⟨hmeas, P₀, hP₀, -, hlaw⟩ := M.haar n hn
    set S : Set (Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) := {X | Xᴴ = X} with hSdef
    have hS : MeasurableSet S :=
      (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
    rw [ae_iff]
    have h1 : μ {ω | ¬ (M.P n ω).IsHermitian} = (μ.map (M.P n)) Sᶜ := by
      rw [Measure.map_apply hmeas hS.compl]; rfl
    rw [h1, hlaw]
    by_cases hg : AEMeasurable (fun U : Matrix.unitaryGroup (Fin n × Fin k) ℂ =>
        (U : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) * P₀ * star (U : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ))
        (QAdvFew.PoQOracle.Supplement.haarU (Fin n × Fin k))
    · rw [Measure.map_apply_of_aemeasurable hg hS.compl]
      have : (fun U : Matrix.unitaryGroup (Fin n × Fin k) ℂ =>
          (U : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) * P₀ * star (U : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)) ⁻¹' Sᶜ = ∅ := by
        ext U
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
        have := isHermitian_mul_mul_conjTranspose (U : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) hP₀.1
        rw [hSdef]
        exact this
      rw [this, measure_empty]
    · rw [Measure.map_of_not_aemeasurable hg]; rfl

end IV1Aux

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht1 : 1 / (k : ℝ) ^ 2 < t) (ht2 : t < 1)
    (M : HaarProjSeq Ω μ k t) (hind : M.Indep) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => SuperaddPerm.opNorm
        (QFairEx.kronMap (projChannel (M.P n ω)) (conjChan (projChannel (M.P n ω)))
          (SuperaddPerm.maxEnt (Fin n)) - Zkt k t))
      atTop (𝓝 0) := by
  filter_upwards [proposition_A_3 μ k hk t ht1 ht2 M hind, IV1Aux.ae_herm μ k t M] with ω hA hH
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => IV1Aux.opNorm_le_sum _)
  rw [show (0 : ℝ) = ∑ a : Fin k × Fin k, ∑ b : Fin k × Fin k, (0 : ℝ) by simp]
  apply tendsto_finset_sum; intro a _
  apply tendsto_finset_sum; intro b _
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  have hent : ∀ n, (QFairEx.kronMap (projChannel (M.P n ω)) (conjChan (projChannel (M.P n ω)))
          (SuperaddPerm.maxEnt (Fin n)) - Zkt k t) (i, p) (j, q) =
        ((n : ℂ))⁻¹ * (block (normChoi (M.P n ω)) i j * block (normChoi (M.P n ω)) q p).trace -
          (-((c0 k t : ℝ) : ℂ) * (if i = j ∧ p = q then 1 else 0)
            - ((c1 k t : ℝ) : ℂ) * (if i = p ∧ j = q then 1 else 0)) := by
    intro n
    rw [Matrix.sub_apply, IV1Aux.choi (M.P n ω) (hH n) i p j q, IV1Aux.Zkt_entry k hk t ht1 ht2 i p j q]
  simp only [hent]
  have := ((hA i j p q).sub (tendsto_const_nhds (x := -((c0 k t : ℝ) : ℂ) * (if i = j ∧ p = q then 1 else 0)
            - ((c1 k t : ℝ) : ℂ) * (if i = p ∧ j = q then 1 else 0)))).norm
  rw [sub_self, norm_zero] at this
  exact this

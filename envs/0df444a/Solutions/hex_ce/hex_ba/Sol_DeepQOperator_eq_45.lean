-- Prove2me | solution 1 for DeepQOperator.eq_45
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:48:24.824384+00:00
-- url     : https://prove2.me/submissions/0bf6fffe-d0f9-4792-9ff3-5baa0b495ea1

import Mathlib
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family
import Definitions.hex_c3.hex_7d.Def_DeepQOperator_Quantizer
import Definitions.hex_88.hex_99.Def_DeepQOperator_ReplyProtocol
import Definitions.hex_7c.hex_1a.Def_DeepQOperator_Sampling

open MeasureTheory ProbabilityTheory

namespace Sol_DQ_eq_45
open DeepQOperator

lemma walsh_abs (r i : ℕ) (v : Fin (2 ^ r)) : |walsh r i v| = 1 := by
  unfold walsh; simp

instance (m : ℕ) : DiscreteMeasurableSpace (Fin sampleSize → Addr m) := inferInstance

lemma uniform_pi (m : ℕ) :
    (uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) =
      Measure.pi (fun _ : Fin sampleSize => uniformOn (Set.univ : Set (Addr m))) := by
  rw [Measure.ext_iff_singleton]
  intro a
  rw [Measure.pi_singleton]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one]
  push_cast
  rw [ENNReal.inv_pow]

lemma integral_uniform (m : ℕ) (f : Addr m → ℝ) :
    ∫ x, f x ∂(uniformOn (Set.univ : Set (Addr m))) = (∑ x, f x) / (nn m : ℝ) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, smul_eq_mul,
    Fintype.card_fin]
  rw [Finset.sum_div, Finset.sum_congr rfl]
  intro x _
  rw [ENNReal.toReal_div]; simp; ring


instance addrNonempty (m : ℕ) : Nonempty (Addr m) := ⟨⟨0, Nat.two_pow_pos _⟩⟩

instance probU (m : ℕ) : IsProbabilityMeasure (uniformOn (Set.univ : Set (Addr m))) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- the summand `f(x) = c_i(x) a_x` -/
noncomputable def fS (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) (x : Addr m) : ℝ :=
  walsh (rr m) i x * θ (Sum.inl x)

lemma fS_sq_le (m : ℕ) (θ : Coord m → ℝ)
    (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) (i : Fin m) (x : Addr m) :
    fS m θ i x ^ 2 ≤ 1 := by
  have h1 : |fS m θ i x| ≤ 1 := by
    unfold fS; rw [abs_mul, walsh_abs, one_mul]; exact abs_le.2 (ha x)
  have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  simpa using this

lemma expect_k (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) (k : Fin sampleSize) (g : ℝ → ℝ) :
    ∫ V, g (fS m θ i (V k)) ∂(uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) =
      (∑ x, g (fS m θ i x)) / (nn m : ℝ) := by
  rw [uniform_pi, integral_comp_eval (μ := fun _ : Fin sampleSize => uniformOn (Set.univ : Set (Addr m))) (i := k) (f := fun x => g (fS m θ i x))
    (Measurable.of_discrete.aestronglyMeasurable), integral_uniform]

lemma bScore_eq (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) :
    bScore m i θ = (∑ x, fS m θ i x) / (nn m : ℝ) / 2 := by
  unfold bScore fS; rw [div_div, mul_comm (2:ℝ)]

lemma sampleMean_eq (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) (V : Fin sampleSize → Addr m) :
    sampleMean i V (fun w => θ (Sum.inl w)) =
      (1 / 2048 : ℝ) * ∑ k, fS m θ i (V k) := by
  unfold sampleMean fS; norm_num

theorem main (m : ℕ) (θ : Coord m → ℝ)
    (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) (i : Fin m) :
    (∀ k : Fin sampleSize,
      ∫ V, walsh (rr m) i (V k) * θ (Sum.inl (V k)) / 2
        ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) =
        bScore m i θ) ∧
    ∫ V, sampleMean i V (fun w => θ (Sum.inl w))
        ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) = bScore m i θ ∧
    ProbabilityTheory.variance (fun V => sampleMean i V (fun w => θ (Sum.inl w)))
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) ≤
      1 / (4 * (sampleSize : ℝ)) ∧
    1 / (4 * (sampleSize : ℝ)) = 1 / 4096 ∧
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m)))
        {V | 3 / 64 < |sampleMean i V (fun w => θ (Sum.inl w)) - bScore m i θ|} ≤
      ENNReal.ofReal (1 / 9) := by
  set μ := (ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) with hμ
  have : IsProbabilityMeasure μ := by rw [hμ, uniform_pi]; infer_instance
  have hE1 : ∀ k : Fin sampleSize,
      ∫ V, walsh (rr m) i (V k) * θ (Sum.inl (V k)) / 2 ∂μ = bScore m i θ := by
    intro k
    have := expect_k m θ i k (fun t => t / 2)
    rw [show (fun V : Fin sampleSize → Addr m => walsh (rr m) i (V k) * θ (Sum.inl (V k)) / 2)
      = fun V => fS m θ i (V k) / 2 from rfl, this, bScore_eq, ← Finset.sum_div]
    ring
  have hE2 : ∫ V, sampleMean i V (fun w => θ (Sum.inl w)) ∂μ = bScore m i θ := by
    simp_rw [sampleMean_eq]
    rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have : ∀ k : Fin sampleSize, ∫ V, fS m θ i (V k) ∂μ = (∑ x, fS m θ i x) / (nn m : ℝ) :=
      fun k => expect_k m θ i k id
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, bScore_eq]
    simp; ring
  have hV : ProbabilityTheory.variance (fun V => sampleMean i V (fun w => θ (Sum.inl w))) μ ≤
      1 / 4096 := by
    simp_rw [sampleMean_eq]
    rw [variance_const_mul]
    have hsum : (fun V : Fin sampleSize → Addr m => ∑ k, fS m θ i (V k)) =
        ∑ k : Fin sampleSize, (fun V : Fin sampleSize → Addr m => fS m θ i (V k)) := by
      ext V; simp
    rw [hsum, IndepFun.variance_sum (fun _ _ => MemLp.of_discrete)]
    · have hb : ∀ k : Fin sampleSize,
          variance (fun V : Fin sampleSize → Addr m => fS m θ i (V k)) μ ≤ 1 := by
        intro k
        refine (variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable).trans ?_
        have := expect_k m θ i k (fun t => t ^ 2)
        rw [show ((fun V : Fin sampleSize → Addr m => fS m θ i (V k)) ^ 2) =
          fun V => fS m θ i (V k) ^ 2 from rfl, this]
        rw [div_le_one (by positivity)]
        calc ∑ x, fS m θ i x ^ 2 ≤ ∑ _x : Addr m, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => fS_sq_le m θ ha i x
          _ = (nn m : ℝ) := by simp
      calc (1 / 2048 : ℝ) ^ 2 * ∑ k, variance (fun V => fS m θ i (V k)) μ
          ≤ (1 / 2048 : ℝ) ^ 2 * ∑ _k : Fin sampleSize, (1 : ℝ) := by
            gcongr with k; exact hb k
        _ = 1 / 4096 := by simp; norm_num
    · intro k _ l _ hkl
      have hind := iIndepFun_pi (μ := fun _ : Fin sampleSize => uniformOn (Set.univ : Set (Addr m)))
        (X := fun _ => fS m θ i) (fun _ => Measurable.of_discrete.aemeasurable)
      rw [hμ, uniform_pi]
      exact hind.indepFun hkl
  refine ⟨hE1, hE2, ?_, by norm_num, ?_⟩
  · refine hV.trans (le_of_eq ?_); norm_num
  · calc μ {V | 3 / 64 < |sampleMean i V (fun w => θ (Sum.inl w)) - bScore m i θ|}
        ≤ μ {V | 3 / 64 ≤ |sampleMean i V (fun w => θ (Sum.inl w)) - μ[fun V =>
            sampleMean i V (fun w => θ (Sum.inl w))]|} := by
          apply measure_mono; intro V hV'; simp only [Set.mem_ofPred_eq] at hV' ⊢
          rw [hE2]; exact hV'.le
      _ ≤ ENNReal.ofReal (variance (fun V => sampleMean i V (fun w => θ (Sum.inl w))) μ /
            (3 / 64) ^ 2) := meas_ge_le_variance_div_sq MemLp.of_discrete (by norm_num)
      _ ≤ ENNReal.ofReal (1 / 9) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by norm_num)]
          linarith

end Sol_DQ_eq_45

open MeasureTheory in
theorem solution (m : ℕ) (_hm : 2 ≤ m) (θ : DeepQOperator.Coord m → ℝ)
    (ha : ∀ v : DeepQOperator.Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) (i : Fin m) :
    (∀ k : Fin DeepQOperator.sampleSize,
      ∫ V, DeepQOperator.walsh (DeepQOperator.rr m) i (V k) * θ (Sum.inl (V k)) / 2
        ∂(ProbabilityTheory.uniformOn
          (Set.univ : Set (Fin DeepQOperator.sampleSize → DeepQOperator.Addr m))) =
        DeepQOperator.bScore m i θ) ∧
    ∫ V, DeepQOperator.sampleMean i V (fun w => θ (Sum.inl w))
        ∂(ProbabilityTheory.uniformOn
          (Set.univ : Set (Fin DeepQOperator.sampleSize → DeepQOperator.Addr m))) =
        DeepQOperator.bScore m i θ ∧
    ProbabilityTheory.variance (fun V => DeepQOperator.sampleMean i V (fun w => θ (Sum.inl w)))
        (ProbabilityTheory.uniformOn
          (Set.univ : Set (Fin DeepQOperator.sampleSize → DeepQOperator.Addr m))) ≤
      1 / (4 * (DeepQOperator.sampleSize : ℝ)) ∧
    1 / (4 * (DeepQOperator.sampleSize : ℝ)) = 1 / 4096 ∧
    (ProbabilityTheory.uniformOn
      (Set.univ : Set (Fin DeepQOperator.sampleSize → DeepQOperator.Addr m)))
        {V | 3 / 64 < |DeepQOperator.sampleMean i V (fun w => θ (Sum.inl w)) -
          DeepQOperator.bScore m i θ|} ≤
      ENNReal.ofReal (1 / 9) :=
  Sol_DQ_eq_45.main m θ ha i

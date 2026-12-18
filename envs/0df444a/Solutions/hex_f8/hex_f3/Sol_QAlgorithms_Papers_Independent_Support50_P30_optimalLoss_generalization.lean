-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P30.optimalLoss_generalization
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T21:29:37.395343+00:00
-- url     : https://prove2.me/submissions/9e3eea00-4e88-49fa-9800-3fc86c717d82

import Theorems.hex_70.hex_0e.Thm_QAlgorithms_Papers_Independent_Support50_P30_generalization_sample_sufficiency
import Definitions.hex_08.hex_c3.Def_QAlgorithms_Papers_Independent_Support50_P30
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Support50.P30
open scoped ENNReal Matrix.Norms.L2Operator
namespace RiskProof
lemma compare {I : Type*} [Nonempty I] (f g : I → ℝ) (e : ℝ)
    (hf : BddBelow (Set.range f)) (h : ∀ i, |g i - f i| ≤ e) :
    |sInf (Set.range f) - sInf (Set.range g)| ≤ e := by
  have hg : BddBelow (Set.range g) := by
    obtain ⟨b,hb⟩ := hf
    refine ⟨b-e,?_⟩
    rintro _ ⟨i,rfl⟩
    linarith [(abs_le.mp (h i)).1,show b ≤ f i from hb ⟨i,rfl⟩]
  rw [abs_le]
  constructor
  · suffices a : sInf (Set.range g) - e ≤ sInf (Set.range f) by linarith
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    linarith [(abs_le.mp (h i)).2,csInf_le hg (Set.mem_range_self i)]
  · suffices a : sInf (Set.range f) - e ≤ sInf (Set.range g) by linarith
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    linarith [(abs_le.mp (h i)).1,csInf_le hf (Set.mem_range_self i)]

set_option maxHeartbeats 650000 in
lemma empiricalBdd {n M : ℕ} (a : QnnDensity n → ℝ) (O : QnnOperator n)
    (V : Set (QnnOperator n)) (hV : V ⊆ unitaryFamily n) (xs : Fin M → QnnDensity n) :
    BddBelow (Set.range (fun U : V => empiricalRisk a O U.val xs)) := by
  let f := fun U : QnnOperator n => empiricalRisk a O U xs
  have cf : Continuous f := by
    unfold f empiricalRisk qnnLoss
    apply continuous_const.mul
    apply continuous_finsetSum
    intro i _
    apply continuous_const.mul
    have a0 : Continuous (fun u : QnnOperator n => u * (xs i).val * u.conjTranspose * O) :=
      ((continuous_id.mul continuous_const).mul continuous_id.matrix_conjTranspose).mul continuous_const
    exact Complex.continuous_re.comp a0.matrix_trace
  have sub : Set.range (fun U : V => empiricalRisk a O U.val xs) ⊆
      f '' Metric.closedBall (0 : QnnOperator n) 1 := by
    rintro _ ⟨U,rfl⟩
    refine ⟨U.val,?_,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary (hV U.property).1]
  exact ((isCompact_closedBall _ _).image cf).bddBelow.mono sub
end RiskProof

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ), 2 ≤ n → 1 ≤ M →
    ∀ (epsilon deltaConf : ℝ), 0 < epsilon → epsilon < 1 →
      0 < deltaConf → deltaConf < 1 →
      C * (((n + 3).choose 3 : ℝ) + Real.log (1 / deltaConf)) / epsilon ^ 2 ≤ (M : ℝ) →
    ∀ (P : Measure (QnnDensity n)), IsProbabilityMeasure P →
    ∀ (a : QnnDensity n → ℝ), Measurable a → (∀ rho, |a rho| ≤ 1) →
    ∀ (O : QnnOperator n), O.IsHermitian → PermutationEquivariant O → specNorm O ≤ 1 →
    ∀ V : Set (QnnOperator n), V.Nonempty → V ⊆ unitaryFamily n →
      (Measure.pi (fun _ : Fin M => P))
        {xs | |sInf (Set.range (fun U : V => empiricalRisk a O U.val xs)) -
          sInf (Set.range (fun U : V => qnnPopulationRisk P a O U.val))| ≤ epsilon} ≥
        ENNReal.ofReal (1 - deltaConf) := by
  obtain ⟨C,hC,bound⟩ := generalization_sample_sufficiency
  refine ⟨C,hC,?_⟩
  intro n M hn hm e d he he' hd hd' h P hP a ma ha O ho hpo hnO V hv hV
  let : Nonempty V := hv.to_subtype
  refine (bound n M hn hm e d he he' hd hd' h P hP a ma ha O ho hpo hnO).trans
    (measure_mono ?_)
  intro xs hxs
  exact RiskProof.compare _ _ e (RiskProof.empiricalBdd a O V hV xs)
    (fun U => hxs U.val (hV U.property))

end

-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:34:20.725174+00:00
-- url     : https://prove2.me/submissions/cd89c0ce-10db-42fc-a9c5-a9047f984121

import Theorems.hex_a1.hex_44.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_12
import Theorems.hex_5c.hex_fd.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_13
import Theorems.hex_95.hex_e2.Thm_ParallelDiffusionLB_NearIsotropic_infra_oracle_measurable

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section

lemma F13b_uniformFinset_isProb {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (hT : T.Nonempty) : IsProbabilityMeasure (uniformFinset T) := by
  constructor
  have hc : (T.card : ℝ≥0∞) ≠ 0 := by simpa using hT.card_pos.ne'
  simp only [uniformFinset, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hc (by simp)

lemma F13b_codebookLaw_isProb (m n : ℕ) (hn : n ≤ 2 ^ m) : IsProbabilityMeasure (codebookLaw m n) := by
  apply F13b_uniformFinset_isProb
  rw [Finset.powersetCard_nonempty]
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hn

lemma F13b_mem_of_pos (m n : ℕ) (T : Finset (Cube m)) (h : 0 < codebookLaw m n {T}) :
    T ∈ (Finset.univ : Finset (Cube m)).powersetCard n := by
  by_contra hT
  apply (lt_irrefl (0 : ℝ≥0∞))
  convert h using 1
  symm
  simp only [codebookLaw, uniformFinset, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, smul_eq_mul]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro S hS
  rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply]
  rw [if_neg]
  rintro rfl
  exact hT hS

lemma F13b_trunc_prefix (L : Layout) (γ ε ρ : ℝ) (k : ℕ) (θ θ' : L.Books)
    (h : PrefixEq k θ θ') : L.truncated γ ε ρ θ k = L.truncated γ ε ρ θ' k := by
  funext q
  unfold Layout.truncated Layout.truncatedTotal
  congr 1
  funext j
  split_ifs with hj
  · unfold Layout.oracleBlock
    rw [h j hj]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [h i (by rw [Fin.lt_def] at hi; omega)]
  · rfl

theorem solution (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Layout) (n : Fin L.B → ℕ) (P : ℕ)
      (ε ρ H : ℝ), L.m = L.d / L.B → 2 ≤ L.m → Real.sqrt 2 * γ ≤ L.m →
      L.sizesValid n → 1 ≤ P → 0 < ε → ε ≤ 1 → 0 < ρ → ρ ≤ 1/10 →
      LargeH L.d L.m L.B P γ ε ρ H → L.separated n H C →
      ∀ R : ℕ, ∀ hR : R < L.B,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (A : ParallelAlgorithm (Query L.d) (E L.d) (E L.d) Ω P R),
      let trunc := fun (r : Fin L.B) (S : L.Books) => L.truncated γ ε ρ S (r.val+1)
      let hRn : R ≤ L.B := Nat.le_of_lt hR
      ((L.instanceLaw n).prod ν).real {Sω |
        A.transcript (fun _ => L.oracle γ ε ρ Sω.1) Sω.2 ≠
          progressiveTranscript A hRn trunc Sω} ≤ R * P * L.B * hidingBudget L.d P ρ ∧
      ((L.instanceLaw n).prod ν).real {Sω |
        A.result (fun _ => L.oracle γ ε ρ Sω.1) Sω.2 ≠
          progressiveResult A hRn trunc Sω} ≤ R * P * L.B * hidingBudget L.d P ρ ∧
      DependsOnPrefix R (progressiveTranscript A hRn trunc) ∧
      DependsOnPrefix R (progressiveResult A hRn trunc) := by
  obtain ⟨C, hC, hA12⟩ := lemma_A_12 γ hγ
  refine ⟨C, hC, ?_⟩
  intro L n P ε ρ H hmfl hm2 hmg hval hP hε hε1 hρ hρ1 hH hsep R hR Ω _ ν _ A trunc hRn
  have hprob : ∀ j, IsProbabilityMeasure (codebookLaw L.m (n j)) :=
    fun j => F13b_codebookLaw_isProb _ _ (hval j).2
  have hvalid : ∀ θ : L.Books, PrefixInSupport (fun j => codebookLaw L.m (n j)) θ L.B →
      L.booksValid θ := by
    intro θ hθ j
    have hmem := F13b_mem_of_pos _ _ _ (hθ j j.isLt)
    rw [Finset.mem_powersetCard] at hmem
    rw [← Finset.card_pos, hmem.2]
    exact (hval j).1
  have hδ : 0 ≤ (P : ℝ) * L.B * hidingBudget L.d P ρ := by
    unfold hidingBudget; positivity
  obtain ⟨h1, h2, -, -⟩ := lemma_A_13 L.B P L.B_pos hP (fun _ => Finset (Cube L.m))
    (fun j => codebookLaw L.m (n j)) (Query L.d) (E L.d) (E L.d)
    (fun S => L.oracle γ ε ρ S) trunc
    (fun θ hθ => (infra_oracle_measurable L γ ε ρ hγ θ (hvalid θ hθ)).1)
    (fun r θ hθ => (infra_oracle_measurable L γ ε ρ hγ θ (hvalid θ hθ)).2.1 (r.val + 1))
    (P * L.B * hidingBudget L.d P ρ) hδ
    (fun r θ θ' _ _ h => F13b_trunc_prefix L γ ε ρ (r.val + 1) θ θ' h)
    (fun r θ hθ batch => hA12 L n P ε ρ H hmfl hm2 hmg hval hP hε hε1 hρ hρ1 hH hsep r θ hθ batch)
    R hRn Ω ν A
  have hdep : DependsOnPrefix R (progressiveTranscript A hRn trunc) := by
    intro θ θ' ω h
    unfold progressiveTranscript
    congr 1
    funext r q
    exact congrFun (F13b_trunc_prefix L γ ε ρ ((Fin.castLE hRn r).val + 1) θ θ'
      (fun j hj => h j (by simp at hj; omega))) q
  have hI : L.instanceLaw n = Measure.pi (fun j => codebookLaw L.m (n j)) := rfl
  refine ⟨?_, ?_, hdep, ?_⟩
  · rw [hI]; refine h1.trans (le_of_eq ?_); ring
  · rw [hI]; refine h2.trans (le_of_eq ?_); ring
  · intro θ θ' ω h
    unfold progressiveResult
    rw [hdep θ θ' ω h]

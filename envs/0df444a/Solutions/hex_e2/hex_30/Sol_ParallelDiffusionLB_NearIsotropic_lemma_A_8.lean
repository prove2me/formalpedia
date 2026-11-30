-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:55:36.309962+00:00
-- url     : https://prove2.me/submissions/236521e9-e5d5-4336-9049-86268eef6c0d

import Theorems.hex_9d.hex_c1.Thm_ParallelDiffusionLB_NearIsotropic_infra_logLikelihood_coord
import Theorems.hex_bb.hex_84.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_4_tails
import Theorems.hex_c7.hex_5e.Thm_ParallelDiffusionLB_NearIsotropic_infra_uniform_laws
import Theorems.hex_be.hex_c7.Thm_ParallelDiffusionLB_NearIsotropic_infra_blockScore_sub_nullScore
open MeasureTheory ProbabilityTheory ParallelDiffusionLB.NearIsotropic
open scoped ENNReal

lemma F11_uniform_prob {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (C : Finset α) (hC : C.Nonempty) :
    IsProbabilityMeasure (uniformFinset C) := by
  constructor
  simp [uniformFinset, Measure.coe_finset_sum]
  rw [ENNReal.inv_mul_cancel] <;> simp [hC.ne_empty]

lemma F11_score_meas {d : ℕ} (μ : Measure (E d)) (τ : ℝ) : Measurable (score μ τ) := by
  unfold score gradient
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)

lemma F11_logLik_cont {m : ℕ} (τ : ℝ) (hτ : 0 < τ) (y : Cube m) : Continuous (logLikelihood τ y) := by
  have h := (infra_logLikelihood_coord m τ hτ).1 y
  have : logLikelihood τ y = fun x : E m => ∑ i, (Real.log 2 -
        Real.log (1 + Real.exp (-(2 * x i * (if y i then 1 else -1)) / τ ^ 2))) := funext fun x => (h x).2
  rw [this]
  refine continuous_finset_sum _ fun i _ => ?_
  refine continuous_const.sub (Continuous.log (by fun_prop) fun x => by positivity)

lemma F11_evidence_eq {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (x : E m) :
    evidence S τ x = S.sup' hS (fun y => logLikelihood τ y x) := by
  unfold evidence; rw [Finset.sup'_eq_csSup_image]

lemma F11_le_evidence {m : ℕ} (S : Finset (Cube m)) (τ : ℝ) (x : E m) {y : Cube m} (hy : y ∈ S) :
    logLikelihood τ y x ≤ evidence S τ x := by
  rw [F11_evidence_eq S ⟨y, hy⟩]; exact Finset.le_sup' (fun y => logLikelihood τ y x) hy

lemma F11_gate_mem {m : ℕ} (B : ℕ) (ε ρ : ℝ) (S : Finset (Cube m)) (τ : ℝ) (x : E m) :
    0 ≤ gate B ε ρ S τ x ∧ gate B ε ρ S τ x ≤ 1 := by
  unfold gate; constructor
  · exact le_min zero_le_one (le_max_left _ _)
  · exact min_le_left _ _

lemma F11_gate_eq_one {m : ℕ} (B : ℕ) (ε ρ : ℝ) (S : Finset (Cube m)) (τ : ℝ) (x : E m)
    (h : cutoff m B ε ρ τ ≤ evidence S τ x) : gate B ε ρ S τ x = 1 := by
  unfold gate
  apply le_antisymm (min_le_left _ _)
  exact le_min le_rfl (le_trans (by linarith) (le_max_right _ _))

lemma F11_gate_meas {m : ℕ} (B : ℕ) (ε ρ : ℝ) (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (hτ : 0 < τ) :
    Measurable (gate B ε ρ S τ) := by
  have hc : Continuous (evidence S τ) := by
    have : evidence S τ = fun x => S.sup' hS (fun y => logLikelihood τ y x) := funext (F11_evidence_eq S hS τ)
    rw [this]
    exact Continuous.finset_sup'_apply hS (fun y _ => F11_logLik_cont τ hτ y)
  unfold gate
  exact (continuous_const.min (continuous_const.max ((continuous_const.add hc).sub continuous_const))).measurable

lemma F11_uniform_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (C : Finset α) {c : α} (hc : c ∈ C) : uniformFinset C {c} = (C.card : ℝ≥0∞)⁻¹ := by
  classical
  simp [uniformFinset, Measure.coe_finsetSum, Measure.dirac_apply', Set.indicator, hc]

lemma F11_gateBudget_pos (m B : ℕ) (hm : 1 ≤ m) (hB : 1 ≤ B) (ε ρ τ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (hτ : 0 < τ) :
    0 < gateBudget m B ε ρ τ := by
  unfold gateBudget localBudget
  have : (0:ℝ) < m := by exact_mod_cast hm
  have : (0:ℝ) < B := by exact_mod_cast hB
  apply lt_min <;> positivity

lemma F11_accept {m : ℕ} (B : ℕ) (hB : 1 ≤ B) (ε ρ : ℝ) (hm : 2 ≤ m)
    (hε : 0 < ε) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/10)
    (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (hτ : 0 < τ) :
    1 - gateBudget m B ε ρ τ ≤ (blockLaw S τ).real {x | gate B ε ρ S τ x = 1} := by
  classical
  set ζ := gateBudget m B ε ρ τ with hζdef
  have hm1 : 1 ≤ m := by omega
  have hζpos : 0 < ζ := F11_gateBudget_pos m B hm1 hB ε ρ τ hε hρ hτ
  have hζle : ζ ≤ ρ ^ 2 / 100 := min_le_left _ _
  have hζ1 : ζ < 1 := by nlinarith
  set ν := stdGaussian (E m)
  set α := informationLevel m τ
  -- per-center acceptance
  set Gy : Cube m → Set (E m) := fun y => {z | cutoff m B ε ρ τ ≤ logLikelihood τ y (vertex y + τ • z)}
  have hGy_meas : ∀ y, MeasurableSet (Gy y) := fun y =>
    measurableSet_le measurable_const ((F11_logLik_cont τ hτ y).measurable.comp (by fun_prop))
  have hGy : ∀ y, ENNReal.ofReal (1 - ζ) ≤ ν (Gy y) := by
    intro y
    have tails := ((lemma_A_4_tails m hm1 τ hτ).2.2) y (-1) (Or.inr rfl)
      (Real.sqrt (8 * m * Real.log (1 / ζ)) / τ) (by positivity)
    have hlog : 0 ≤ Real.log (1 / ζ) := Real.log_nonneg (by rw [le_div_iff₀ hζpos]; linarith)
    have hmR : (0:ℝ) < m := by exact_mod_cast hm1
    have hexp : Real.exp (-(τ ^ 2 * (Real.sqrt (8 * m * Real.log (1 / ζ)) / τ) ^ 2) / (8 * m)) = ζ := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      have : τ ^ 2 * (8 * m * Real.log (1 / ζ) / τ ^ 2) / (8 * m) = Real.log (1 / ζ) := by
        field_simp
      rw [neg_div, this, Real.exp_neg, Real.exp_log (by positivity)]; simp
    rw [hexp] at tails
    have hsub : (Gy y)ᶜ ⊆ {z | Real.sqrt (8 * m * Real.log (1 / ζ)) / τ ≤
        -1 * (logLikelihood τ y (vertex y + τ • z) - m * informationLevel m τ)} := by
      intro z hz
      simp only [Gy, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hz
      simp only [Set.mem_setOf_eq]
      unfold cutoff at hz
      linarith
    have h1 : ν (Gy y)ᶜ ≤ ENNReal.ofReal ζ := by
      calc ν (Gy y)ᶜ ≤ ν _ := measure_mono hsub
        _ = ENNReal.ofReal (ν.real _) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal ζ := ENNReal.ofReal_le_ofReal tails
    rw [prob_compl_eq_one_sub (hGy_meas y)] at h1
    have : ENNReal.ofReal (1 - ζ) = 1 - ENNReal.ofReal ζ := by
      rw [ENNReal.ofReal_sub _ hζpos.le, ENNReal.ofReal_one]
    rw [this]
    have hne : ν (Gy y) ≠ ⊤ := measure_ne_top _ _
    calc 1 - ENNReal.ofReal ζ ≤ 1 - (1 - ν (Gy y)) := tsub_le_tsub_left h1 _
      _ ≤ ν (Gy y) := by
        rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  -- the set of good (center, noise) pairs
  set C := S.image vertex
  have hC : C.Nonempty := hS.image _
  have hcode : codePrior S = uniformFinset C :=
    (infra_uniform_laws ⟨1, 1, 0, Nat.one_pos, Nat.one_pos⟩ (fun _ => ∅) (fun _ => 0) m S).1
  haveI : IsProbabilityMeasure (uniformFinset C) := F11_uniform_prob C hC
  set Gc : E m → Set (E m) := fun c => ⋃ y ∈ S.filter (fun y => vertex y = c), Gy y
  have hGc_meas : ∀ c, MeasurableSet (Gc c) := fun c =>
    Finset.measurableSet_biUnion _ (fun y _ => hGy_meas y)
  set A' : Set (E m × E m) := ⋃ c ∈ C, ({c} : Set (E m)) ×ˢ Gc c
  have hA'meas : ∀ c ∈ C, MeasurableSet (({c} : Set (E m)) ×ˢ Gc c) := fun c _ =>
    (measurableSet_singleton c).prod (hGc_meas c)
  have hA' : ((uniformFinset C).prod ν) A' = ∑ c ∈ C, (C.card : ℝ≥0∞)⁻¹ * ν (Gc c) := by
    rw [measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [Measure.prod_prod, F11_uniform_singleton C hc]
    · intro c _ c' _ hcc'
      simp only [Function.onFun]
      rw [Set.disjoint_prod]; left; simpa using hcc'
    · exact hA'meas
  have hA'ge : ENNReal.ofReal (1 - ζ) ≤ ((uniformFinset C).prod ν) A' := by
    rw [hA']
    calc ENNReal.ofReal (1 - ζ) = ∑ c ∈ C, (C.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - ζ) := by
          rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (by simp [hC.ne_empty]) (by simp), one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun c hc => mul_le_mul_right ?_ _
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
        exact (hGy y).trans (measure_mono (Set.subset_biUnion_of_mem
          (u := fun y => Gy y) (by simp [hy])))
  -- push forward
  have hsubset : A' ⊆ (fun p : E m × E m => p.1 + τ • p.2) ⁻¹' {x | gate B ε ρ S τ x = 1} := by
    intro p hp
    simp only [A', Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff] at hp
    obtain ⟨c, _, hc1, hc2⟩ := hp
    simp only [Gc, Set.mem_iUnion, Finset.mem_filter] at hc2
    obtain ⟨y, ⟨hyS, hyc⟩, hz⟩ := hc2
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    apply F11_gate_eq_one
    refine le_trans ?_ (F11_le_evidence S τ _ hyS)
    simp only [Gy, Set.mem_setOf_eq] at hz
    rwa [hc1, ← hyc]
  have hmap : ENNReal.ofReal (1 - ζ) ≤ blockLaw S τ {x | gate B ε ρ S τ x = 1} := by
    unfold blockLaw smoothLaw
    rw [hcode]
    calc ENNReal.ofReal (1 - ζ) ≤ ((uniformFinset C).prod ν) A' := hA'ge
      _ ≤ ((uniformFinset C).prod ν) ((fun p : E m × E m => p.1 + τ • p.2) ⁻¹' _) := measure_mono hsubset
      _ ≤ _ := Measure.le_map_apply (by fun_prop) _
  haveI : IsProbabilityMeasure (blockLaw S τ) := by
    unfold blockLaw smoothLaw; rw [hcode]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hmap

theorem solution (m B : ℕ) (hB : 1 ≤ B) (γ ε ρ : ℝ)
    (hγ : 0 < γ) (hm : 2 ≤ m) (hmg : Real.sqrt 2 * γ ≤ m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/10)
    (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (hτ : γ ≤ τ) :
    1 - gateBudget m B ε ρ τ ≤ (blockLaw S τ).real {x | gate B ε ρ S τ x = 1} ∧
    squaredError (blockLaw S τ) (localAnswer B ε S τ) (blockScore S τ) ≤
      ENNReal.ofReal (localBudget B ε ^ 2 / (4 * τ ^ 2)) ∧
    ∀ x, ‖localAnswer B ε S τ x - nullScore m τ x‖ ≤ 2 * Real.sqrt m / τ ^ 2 := by
  have hτ0 : 0 < τ := lt_of_lt_of_le hγ hτ
  refine ⟨F11_accept B hB ε ρ hm hε hρ hρ1 S hS τ hτ0, ?_, ?_⟩
  · unfold localAnswer
    split_ifs with h
    · refine le_trans (le_of_eq ?_) h
      unfold fisherError squaredError
      congr 1; funext x; rw [norm_sub_rev]
    · unfold squaredError; simp
  · intro x
    unfold localAnswer
    split_ifs
    · simp; positivity
    · exact infra_blockScore_sub_nullScore S hS τ hτ0 x

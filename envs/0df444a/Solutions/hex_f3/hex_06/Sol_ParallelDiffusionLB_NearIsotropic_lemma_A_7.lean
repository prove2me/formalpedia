-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:09:38.354036+00:00
-- url     : https://prove2.me/submissions/e1a48f8d-bbcd-45c8-bae3-a2d9f6b6d2e5

import Theorems.hex_e2.hex_30.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_8
import Theorems.hex_9d.hex_c1.Thm_ParallelDiffusionLB_NearIsotropic_infra_logLikelihood_coord
import Theorems.hex_c7.hex_5e.Thm_ParallelDiffusionLB_NearIsotropic_infra_uniform_laws
import Theorems.hex_75.hex_c5.Thm_ParallelDiffusionLB_NearIsotropic_infra_layout_join
import Theorems.hex_e7.hex_59.Thm_ParallelDiffusionLB_NearIsotropic_infra_targetLaw_product
import Theorems.hex_0e.hex_61.Thm_ParallelDiffusionLB_NearIsotropic_infra_score_centerLaw
import Theorems.hex_88.hex_b4.Thm_ParallelDiffusionLB_NearIsotropic_infra_smoothLaw_smoothLaw
import Theorems.hex_72.hex_b1.Thm_ParallelDiffusionLB_NearIsotropic_infra_smoothDensity_smoothLaw
import Theorems.hex_95.hex_e2.Thm_ParallelDiffusionLB_NearIsotropic_infra_oracle_measurable
import Theorems.hex_be.hex_c7.Thm_ParallelDiffusionLB_NearIsotropic_infra_blockScore_sub_nullScore
open MeasureTheory ProbabilityTheory ParallelDiffusionLB.NearIsotropic
open scoped ENNReal

lemma F11b_uniform_prob {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (C : Finset α)
    (hC : C.Nonempty) : IsProbabilityMeasure (uniformFinset C) := by
  constructor
  simp [uniformFinset]
  rw [ENNReal.inv_mul_cancel] <;> simp [hC.ne_empty]

lemma F11b_score_meas {d : ℕ} (μ : Measure (E d)) (τ : ℝ) : Measurable (score μ τ) := by
  unfold score gradient
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)

lemma F11b_logLik_cont {m : ℕ} (τ : ℝ) (hτ : 0 < τ) (y : Cube m) : Continuous (logLikelihood τ y) := by
  have h := (infra_logLikelihood_coord m τ hτ).1 y
  have : logLikelihood τ y = fun x : E m => ∑ i, (Real.log 2 -
        Real.log (1 + Real.exp (-(2 * x i * (if y i then 1 else -1)) / τ ^ 2))) := funext fun x => (h x).2
  rw [this]
  refine continuous_finsetSum _ fun i _ => ?_
  refine continuous_const.sub (Continuous.log (by fun_prop) fun x => by positivity)

lemma F11b_gate_mem {m : ℕ} (B : ℕ) (ε ρ : ℝ) (S : Finset (Cube m)) (τ : ℝ) (x : E m) :
    0 ≤ gate B ε ρ S τ x ∧ gate B ε ρ S τ x ≤ 1 := by
  unfold gate; constructor
  · exact le_min zero_le_one (le_max_left _ _)
  · exact min_le_left _ _

lemma F11b_gate_meas {m : ℕ} (B : ℕ) (ε ρ : ℝ) (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ)
    (hτ : 0 < τ) : Measurable (gate B ε ρ S τ) := by
  have hc : Continuous (evidence S τ) := by
    have : evidence S τ = fun x => S.sup' hS (fun y => logLikelihood τ y x) := by
      funext x; unfold evidence; rw [Finset.sup'_eq_csSup_image]
    rw [this]
    exact Continuous.finset_sup'_apply hS (fun y _ => F11b_logLik_cont τ hτ y)
  unfold gate
  exact (continuous_const.min (continuous_const.max ((continuous_const.add hc).sub continuous_const))).measurable

lemma F11b_localAnswer_meas {m : ℕ} (B : ℕ) (ε : ℝ) (S : Finset (Cube m)) (τ : ℝ) :
    Measurable (localAnswer B ε S τ) := by
  unfold localAnswer; split_ifs
  · exact F11b_score_meas _ _
  · exact F11b_score_meas _ _

lemma F11b_codePrior_prob {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) :
    IsProbabilityMeasure (codePrior S) := by
  rw [(infra_uniform_laws ⟨1, 1, 0, Nat.one_pos, Nat.one_pos⟩ (fun _ => ∅) (fun _ => 0) m S).1]
  exact F11b_uniform_prob _ (hS.image _)

lemma F11b_cubePrior_prob (m : ℕ) : IsProbabilityMeasure (cubePrior m) := by
  rw [(infra_uniform_laws ⟨1, 1, 0, Nat.one_pos, Nat.one_pos⟩ (fun _ => ∅) (fun _ => 0) m ∅).2.1]
  exact F11b_uniform_prob _ (Finset.univ_nonempty.image _)

lemma F11b_smooth_prob {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ] (τ : ℝ) :
    IsProbabilityMeasure (smoothLaw μ τ) := by
  unfold smoothLaw; exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma F11b_card_lt {B : ℕ} (j : Fin B) :
    ((Finset.univ.filter (fun i : Fin B => i < j)).card : ℝ) = (j : ℕ) := by
  have : (Finset.univ.filter (fun i : Fin B => i < j)) = (Finset.univ.filter (fun i : Fin B => (i : ℕ) < j)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
  rw [this, Fin.card_filter_val_lt]; simp [j.isLt.le]

lemma F11b_sum_fin (B : ℕ) : ∑ j : Fin B, ((j : ℕ) : ℝ) = (B : ℝ) * (B - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) B]
  have h := Finset.sum_range_id_mul_two B
  have : (∑ i ∈ Finset.range B, (i : ℝ)) = ((∑ i ∈ Finset.range B, i : ℕ) : ℝ) := by push_cast; rfl
  rw [this]
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB; simp
  have h2 : ((∑ i ∈ Finset.range B, i : ℕ) : ℝ) * 2 = (B : ℝ) * ((B - 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hB] at h2; push_cast at h2; linarith

/-- Pointwise blockwise bound. -/
lemma F11b_block_pt {m : ℕ} (s0 b s : E m) (G N c : ℝ) (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    (hcase : b = s0 ∨ b = s) (hbs : ‖s - s0‖ ^ 2 ≤ c) (hc : 0 ≤ c)
    (hN : G ≠ 1 → 1 ≤ N) (hN0 : 0 ≤ N) :
    ‖s0 + G • (b - s0) - s‖ ^ 2 ≤ ‖b - s‖ ^ 2 + N * c := by
  rcases hcase with h | h
  · subst h; simp; positivity
  · subst h
    have : s0 + G • (b - s0) - b = (1 - G) • (s0 - b) := by
      module
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev, sub_self, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    by_cases hG : G = 1
    · subst hG; simp; positivity
    · have := hN hG
      have h1 : (1 - G) ^ 2 ≤ 1 := by nlinarith
      calc (1 - G) ^ 2 * ‖b - s0‖ ^ 2 ≤ 1 * c := by
            apply mul_le_mul h1 hbs (by positivity) zero_le_one
        _ ≤ N * c := by nlinarith

lemma F11_gateBudget_pos' (m B : ℕ) (hm : 1 ≤ m) (hB : 1 ≤ B) (ε ρ τ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hτ : 0 < τ) : 0 < gateBudget m B ε ρ τ := by
  unfold gateBudget localBudget
  have : (0:ℝ) < m := by exact_mod_cast hm
  have : (0:ℝ) < B := by exact_mod_cast hB
  apply lt_min <;> positivity

lemma F11b_join_sub (L : Layout) (a a' : Fin L.B → E L.m) (z : E L.pad) :
    ‖L.join a z - L.join a' z‖ ^ 2 = ∑ j, ‖a j - a' j‖ ^ 2 := by
  have hj := infra_layout_join L
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (L.join a' z), hj.2.2.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.1]
  simp [sub_eq_add_neg]

lemma F11b_pointwise (L : Layout) (γ ε ρ τ : ℝ) (hτ : 0 < τ) (S : L.Books) (hS : L.booksValid S)
    (u : Fin L.B → E L.m) (z : E L.pad) :
    ‖L.totalOracle ε ρ τ S (L.join u z) - score (L.centerLaw S) τ (L.join u z)‖ ^ 2 ≤
      ∑ j, (‖localAnswer L.B ε (S j) τ (u j) - blockScore (S j) τ (u j)‖ ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j),
          (if gate L.B ε ρ (S i) τ (u i) = 1 then (0:ℝ) else 1)) * (4 * L.m / τ ^ 4)) := by
  classical
  have hj := infra_layout_join L
  rw [infra_score_centerLaw L S hS τ hτ]
  unfold Layout.totalOracle
  simp only [hj.1, hj.2.1]
  rw [F11b_join_sub]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold Layout.oracleBlock
  simp only [hj.1]
  apply F11b_block_pt
  · exact Finset.prod_nonneg fun i _ => (F11b_gate_mem _ _ _ _ _ _).1
  · exact Finset.prod_le_one (fun i _ => (F11b_gate_mem _ _ _ _ _ _).1) (fun i _ => (F11b_gate_mem _ _ _ _ _ _).2)
  · unfold localAnswer; split_ifs <;> simp
  · have h := infra_blockScore_sub_nullScore (S j) (hS j) τ hτ (u j)
    have h0 : 0 ≤ ‖blockScore (S j) τ (u j) - nullScore L.m τ (u j)‖ := norm_nonneg _
    calc _ ≤ (2 * Real.sqrt L.m / τ ^ 2) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 4 * L.m / τ ^ 4 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  · positivity
  · intro hG
    by_contra hN
    push Not at hN
    apply hG
    apply Finset.prod_eq_one
    intro i hi
    by_contra hgi
    have : (if gate L.B ε ρ (S i) τ (u i) = 1 then (0:ℝ) else 1) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j),
          (if gate L.B ε ρ (S i) τ (u i) = 1 then (0:ℝ) else 1) :=
      Finset.single_le_sum (f := fun i => (if gate L.B ε ρ (S i) τ (u i) = 1 then (0:ℝ) else 1))
        (fun i _ => by split_ifs <;> norm_num) hi
    rw [if_neg hgi] at this; linarith
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

lemma F11b_err (L : Layout) (γ ε ρ : ℝ) (hγ : 0 < γ) (hm : 2 ≤ L.m) (hmg : Real.sqrt 2 * γ ≤ L.m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/10)
    (S : L.Books) (hS : L.booksValid S) (τ : ℝ) (hτ : γ ≤ τ) :
    squaredError (L.targetLaw S τ) (L.totalOracle ε ρ τ S) (score (L.centerLaw S) τ) ≤
      ENNReal.ofReal (L.B * (L.B + 1) * localBudget L.B ε ^ 2 / (8 * τ ^ 2)) := by
  classical
  have hτ0 : 0 < τ := lt_of_lt_of_le hγ hτ
  have hB1 : 1 ≤ L.B := L.B_pos
  haveI hpj : ∀ j, IsProbabilityMeasure (blockLaw (S j) τ) := fun j => by
    haveI := F11b_codePrior_prob (S j) (hS j); exact F11b_smooth_prob _ _
  haveI : IsProbabilityMeasure (nullLaw L.pad τ) := by
    haveI := F11b_cubePrior_prob L.pad; exact F11b_smooth_prob _ _
  set η := localBudget L.B ε
  set ζ := gateBudget L.m L.B ε ρ τ
  set c : ℝ := 4 * L.m / τ ^ 4
  set P := (Measure.pi fun j => blockLaw (S j) τ).prod (nullLaw L.pad τ)
  have hmapj : ∀ j, P.map (fun p => p.1 j) = blockLaw (S j) τ := by
    intro j
    have : (fun p : (Fin L.B → E L.m) × E L.pad => p.1 j) = (fun u => u j) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply j) measurable_fst, Measure.map_fst_prod]
    simp only [measure_univ, one_smul]
    exact (measurePreserving_eval (fun j => blockLaw (S j) τ) j).map_eq
  set Gi : Fin L.B → (Fin L.B → E L.m) × E L.pad → ℝ≥0∞ := fun i p =>
    {x | gate L.B ε ρ (S i) τ x = 1}ᶜ.indicator 1 (p.1 i)
  set Fj : Fin L.B → (Fin L.B → E L.m) × E L.pad → ℝ≥0∞ := fun j p =>
    ENNReal.ofReal (‖localAnswer L.B ε (S j) τ (p.1 j) - blockScore (S j) τ (p.1 j)‖ ^ 2)
  have hgmeas : ∀ i, MeasurableSet {x | gate L.B ε ρ (S i) τ x = 1} := fun i =>
    measurableSet_eq_fun (F11b_gate_meas _ _ _ _ (hS i) τ hτ0) measurable_const
  have hGi_meas : ∀ i, Measurable (Gi i) := fun i =>
    (measurable_one.indicator (hgmeas i).compl).comp ((measurable_pi_apply i).comp measurable_fst)
  have hFj_meas : ∀ j, Measurable (Fj j) := fun j => by
    apply Measurable.ennreal_ofReal
    exact (((F11b_localAnswer_meas _ _ _ _).sub (F11b_score_meas _ _)).norm.pow_const 2).comp
      ((measurable_pi_apply j).comp measurable_fst)
  have hpt : ∀ p : (Fin L.B → E L.m) × E L.pad,
      ENNReal.ofReal (‖L.totalOracle ε ρ τ S (L.join p.1 p.2) - score (L.centerLaw S) τ (L.join p.1 p.2)‖ ^ 2)
        ≤ ∑ j, (Fj j p + (∑ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j), Gi i p) * ENNReal.ofReal c) := by
    intro p
    refine (ENNReal.ofReal_le_ofReal (F11b_pointwise L γ ε ρ τ hτ0 S hS p.1 p.2)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by
      have : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j),
          (if gate L.B ε ρ (S i) τ (p.1 i) = 1 then (0:ℝ) else 1) :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)
      (by positivity)), ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by split_ifs <;> norm_num)]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Gi, Set.indicator, Set.mem_compl_iff, Set.mem_setOf_eq, Pi.one_apply]
    split_ifs <;> simp
  have hF : ∀ j, ∫⁻ p, Fj j p ∂P ≤ ENNReal.ofReal (η ^ 2 / (4 * τ ^ 2)) := by
    intro j
    have hA8 := (lemma_A_8 L.m L.B hB1 γ ε ρ hγ hm hmg hε hε1 hρ hρ1 (S j) (hS j) τ hτ).2.1
    refine le_trans (le_of_eq ?_) hA8
    have hg : Measurable (fun p : (Fin L.B → E L.m) × E L.pad => p.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    rw [squaredError, ← hmapj j, lintegral_map _ hg]
    exact ((((F11b_localAnswer_meas _ _ _ _).sub (F11b_score_meas _ _)).norm.pow_const 2).ennreal_ofReal)
  have hG : ∀ i, ∫⁻ p, Gi i p ∂P ≤ ENNReal.ofReal ζ := by
    intro i
    have hA8 := (lemma_A_8 L.m L.B hB1 γ ε ρ hγ hm hmg hε hε1 hρ hρ1 (S i) (hS i) τ hτ).1
    have h1 : ∫⁻ p, Gi i p ∂P = blockLaw (S i) τ {x | gate L.B ε ρ (S i) τ x = 1}ᶜ := by
      have hg : Measurable (fun p : (Fin L.B → E L.m) × E L.pad => p.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      rw [← lintegral_indicator_one (hgmeas i).compl, ← hmapj i,
        lintegral_map (measurable_one.indicator (hgmeas i).compl) hg]
    rw [h1, ← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [measureReal_compl (hgmeas i), probReal_univ]; linarith
  rw [squaredError, infra_targetLaw_product]
  refine (lintegral_map_le _ _).trans ?_
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finset_sum]
  swap
  · intro j _; exact (hFj_meas j).add ((Finset.measurable_sum _ fun i _ => hGi_meas i).mul_const _)
  have hsum : ∀ j, ∫⁻ p, (Fj j p + (∑ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j), Gi i p) *
      ENNReal.ofReal c) ∂P ≤ ENNReal.ofReal (η ^ 2 / (4 * τ ^ 2) + (j : ℕ) * ζ * c) := by
    intro j
    rw [lintegral_add_left (hFj_meas j), lintegral_mul_const _ (Finset.measurable_sum _ fun i _ => hGi_meas i),
      lintegral_finset_sum _ (fun i _ => hGi_meas i)]
    have hζ0 : 0 ≤ ζ := (F11_gateBudget_pos' L.m L.B (by omega) hB1 ε ρ τ hε hρ hτ0).le
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (hF j) ?_
    calc (∑ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j), ∫⁻ p, Gi i p ∂P) * ENNReal.ofReal c
        ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j), ENNReal.ofReal ζ) * ENNReal.ofReal c := by
          gcongr with i; exact hG i
      _ = ENNReal.ofReal ((j : ℕ) * ζ * c) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [← F11b_card_lt j]
  refine (Finset.sum_le_sum fun j _ => hsum j).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by
    have := (F11_gateBudget_pos' L.m L.B (by omega) hB1 ε ρ τ hε hρ hτ0).le; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, F11b_sum_fin]
  have hζ : ζ ≤ η ^ 2 * τ ^ 2 / (16 * L.m) := min_le_right _ _
  have hmR : (0:ℝ) < L.m := by exact_mod_cast (show 0 < L.m by omega)
  have hBR : (1:ℝ) ≤ L.B := by exact_mod_cast hB1
  have hζc : ζ * c ≤ η ^ 2 / (4 * τ ^ 2) := by
    calc ζ * c ≤ η ^ 2 * τ ^ 2 / (16 * L.m) * c := by
          apply mul_le_mul_of_nonneg_right hζ (by positivity)
      _ = η ^ 2 / (4 * τ ^ 2) := by simp only [c]; field_simp; ring
  have hB0 : 0 ≤ (L.B : ℝ) * (L.B - 1) / 2 := by
    apply div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  calc (L.B : ℝ) * (η ^ 2 / (4 * τ ^ 2)) + (L.B : ℝ) * (L.B - 1) / 2 * ζ * c
      = (L.B : ℝ) * (η ^ 2 / (4 * τ ^ 2)) + (L.B : ℝ) * (L.B - 1) / 2 * (ζ * c) := by ring
    _ ≤ (L.B : ℝ) * (η ^ 2 / (4 * τ ^ 2)) + (L.B : ℝ) * (L.B - 1) / 2 * (η ^ 2 / (4 * τ ^ 2)) := by
        gcongr
    _ = L.B * (L.B + 1) * η ^ 2 / (8 * τ ^ 2) := by field_simp; ring

theorem solution (L : Layout) (hfloor : L.m = L.d / L.B)
    (γ ε ρ : ℝ) (hγ : 0 < γ) (hm : 2 ≤ L.m) (hmg : Real.sqrt 2 * γ ≤ L.m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/10)
    (S : L.Books) (hS : L.booksValid S) :
    (∀ τ : ℝ, γ ≤ τ →
      squaredError (L.targetLaw S τ) (L.totalOracle ε ρ τ S) (score (L.centerLaw S) τ) ≤
        ENNReal.ofReal (L.B * (L.B + 1) * localBudget L.B ε ^ 2 / (8 * τ ^ 2)) ∧
      (L.B : ℝ) * (L.B + 1) * localBudget L.B ε ^ 2 / (8 * τ ^ 2) ≤ ε ^ 2 / (256 * τ ^ 2)) ∧
    LegalOracle (L.targetLaw S γ) ε (L.oracle γ ε ρ S) := by
  have hB1 : (1:ℝ) ≤ L.B := by exact_mod_cast L.B_pos
  have hnum : ∀ τ : ℝ, γ ≤ τ →
      (L.B : ℝ) * (L.B + 1) * localBudget L.B ε ^ 2 / (8 * τ ^ 2) ≤ ε ^ 2 / (256 * τ ^ 2) := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hγ hτ
    unfold localBudget
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (L.B : ℝ) * (L.B + 1) * (ε / (8 * L.B)) ^ 2 = (L.B + 1) / L.B * ε ^ 2 / 64 := by
      field_simp; ring
    rw [this]
    have h2 : ((L.B : ℝ) + 1) / L.B ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have : 0 ≤ ε ^ 2 * τ ^ 2 := by positivity
    nlinarith
  refine ⟨fun τ hτ => ⟨F11b_err L γ ε ρ hγ hm hmg hε hε1 hρ hρ1 S hS τ hτ, hnum τ hτ⟩, ?_⟩
  refine ⟨(infra_oracle_measurable L γ ε ρ hγ S hS).1, fun σ => ?_⟩
  have hσ := σ.2
  set τ := Real.sqrt (γ ^ 2 + σ.1 ^ 2) with hτdef
  have hγτ : γ ≤ τ := by
    rw [hτdef]; apply Real.le_sqrt_of_sq_le; nlinarith
  have hστ : σ.1 ^ 2 ≤ τ ^ 2 := by rw [hτdef, Real.sq_sqrt (by positivity)]; nlinarith
  have hcl := (infra_uniform_laws L S (fun _ => 0) 1 ∅).2.2.1
  have hne : ((Fintype.piFinset S ×ˢ (Finset.univ : Finset (Cube L.pad))).image
      (fun yz => L.join (fun j => vertex (yz.1 j)) (vertex yz.2))).Nonempty :=
    ((Fintype.piFinset_nonempty.2 hS).product Finset.univ_nonempty).image _
  haveI : IsProbabilityMeasure (L.centerLaw S) := by rw [hcl]; exact F11b_uniform_prob _ hne
  have hlaw : smoothLaw (L.targetLaw S γ) σ.1 = L.targetLaw S τ := by
    unfold Layout.targetLaw
    exact infra_smoothLaw_smoothLaw _ γ σ.1 hγ.le hσ.le
  have hscore : score (L.targetLaw S γ) σ.1 = score (L.centerLaw S) τ := by
    unfold score Layout.targetLaw
    congr 1; funext x
    rw [infra_smoothDensity_smoothLaw _ γ σ.1 hγ.le hσ x]
  have horacle : (fun x => L.oracle γ ε ρ S (x, σ)) = L.totalOracle ε ρ τ S := rfl
  rw [hlaw, hscore, horacle]
  refine (F11b_err L γ ε ρ hγ hm hmg hε hε1 hρ hρ1 S hS τ hγτ).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (hnum τ hγτ).trans ?_
  have hτ0 : 0 < τ := lt_of_lt_of_le hγ hγτ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ ε ^ 2 := sq_nonneg _
  nlinarith

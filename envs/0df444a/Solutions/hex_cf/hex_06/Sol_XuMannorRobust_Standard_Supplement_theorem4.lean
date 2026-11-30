-- Prove2me | solution 1 for XuMannorRobust.Standard.Supplement.theorem4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:32:23.523255+00:00
-- url     : https://prove2.me/submissions/37ff1863-c241-4ffa-a92d-94c5dafcd128

import Mathlib
import Definitions.hex_c2.hex_70.Def_XuMannorRobust_Standard_Losses
import Definitions.hex_90.hex_86.Def_XuMannorRobust_Quantile_IsPseudoRobust

open MeasureTheory XuMannorRobust.Quantile

open XuMannorRobust
open XuMannorRobust.Standard

/-- Theorem 4: pseudo-robust expected loss, with sample-dependent coverage. -/
theorem solution {Z H : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (l : H → Z → ℝ) (M : ℝ)
    (hl_bound : ∀ h z, 0 ≤ l h z ∧ l h z ≤ M)
    (hl_meas : ∀ h, Measurable (l h))
    {n : ℕ} (hn : 0 < n) (A : (Fin n → Z) → H)
    (K : ℕ) (ε : (Fin n → Z) → ℝ) (nhat : (Fin n → Z) → ℕ)
    (hA : IsPseudoRobust l A K ε nhat) (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => μ) {s : Fin n → Z | ¬
      (|expectedLoss μ l (A s) - empiricalLoss l (A s) s| ≤
        ((nhat s : ℝ) / (n : ℝ)) * ε s + M *
          (((n : ℝ) - (nhat s : ℝ)) / (n : ℝ) +
            Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ))))}
      ≤ ENNReal.ofReal δ := by
        obtain ⟨hnhat, C, hCm, hCd, hCu, hS⟩ := hA
        set P := (Measure.pi fun _ : Fin n => μ) with hP
        set t := Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)) with ht
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        -- cells
        have hcov : ∀ z, ∃ i, z ∈ C i := by
          intro z
          have : z ∈ (⋃ i, C i) := by rw [hCu]; trivial
          simpa using this
        choose c hc using hcov
        have huniq : ∀ i z, z ∈ C i → i = c z := by
          intro i z hz
          by_contra hne
          exact Set.disjoint_left.mp (hCd hne) hz (hc z)
        set ind : Fin K → Z → ℝ := fun i z => (C i).indicator (fun _ => (1 : ℝ)) z with hind_def
        have hind : ∀ i z, ind i z = if i = c z then 1 else 0 := by
          intro i z
          simp only [hind_def, Set.indicator]
          by_cases h : z ∈ C i
          · rw [if_pos h, if_pos (huniq i z h)]
          · rw [if_neg h, if_neg]
            rintro rfl; exact h (hc z)
        have hind_meas : ∀ i, Measurable (ind i) := fun i => measurable_const.indicator (hCm i)
        have hint : ∀ f : Z → ℝ, Measurable f → ∀ R : ℝ, (∀ z, |f z| ≤ R) → Integrable f μ := by
          intro f hf R hR
          exact Integrable.of_bound hf.aestronglyMeasurable R (Filter.Eventually.of_forall fun z => by
            simpa [Real.norm_eq_abs] using hR z)
        have hind01 : ∀ i z, 0 ≤ ind i z ∧ ind i z ≤ 1 := by
          intro i z; rw [hind]; split_ifs <;> norm_num
        set p : Fin K → ℝ := fun i => ∫ z, ind i z ∂μ with hp_def
        set d : Fin K → (Fin n → Z) → ℝ := fun i s => p i - (1 / (n : ℝ)) * ∑ j, ind i (s j) with hd_def
        -- deterministic part
        have hdet : ∀ s : Fin n → Z, (∀ B : Finset (Fin K), ∑ i ∈ B, d i s < t ∧ -(∑ i ∈ B, d i s) < t) →
            |expectedLoss μ l (A s) - empiricalLoss l (A s) s| ≤
              ((nhat s : ℝ) / (n : ℝ)) * ε s + M * (((n : ℝ) - (nhat s : ℝ)) / (n : ℝ) + t) := by
          intro s hgood
          obtain ⟨S, hSc, hSr⟩ := hS s
          set h := A s with hh
          have hM : 0 ≤ M := le_trans (hl_bound h (s ⟨0, hn⟩)).1 (hl_bound h (s ⟨0, hn⟩)).2
          have hindint : ∀ i, Integrable (ind i) μ := fun i =>
            hint _ (hind_meas i) 1 (fun z => by rw [abs_le]; constructor <;> linarith [hind01 i z])
          have hlint : ∀ i, Integrable (fun z => ind i z * l h z) μ :=
            fun i => hint _ ((hind_meas i).mul (hl_meas h)) M (fun z => by
              rw [abs_le]; have := hind01 i z; have := hl_bound h z; constructor <;> nlinarith)
          have hp0 : ∀ i, 0 ≤ p i := fun i => integral_nonneg (fun z => (hind01 i z).1)
          have hIbd : ∀ i, 0 ≤ ∫ z, ind i z * l h z ∂μ ∧ ∫ z, ind i z * l h z ∂μ ≤ M * p i := by
            intro i
            constructor
            · exact integral_nonneg (fun z => mul_nonneg (hind01 i z).1 (hl_bound h z).1)
            · show _ ≤ M * ∫ z, ind i z ∂μ
              rw [← integral_const_mul]
              apply integral_mono (hlint i) ((hindint i).const_mul M)
              intro z; have := hind01 i z; have := hl_bound h z; simp only; nlinarith
          have hex : ∀ i, ∃ a : ℝ, 0 ≤ a ∧ a ≤ M ∧ a * p i = ∫ z, ind i z * l h z ∂μ ∧
              ∀ j ∈ S, s j ∈ C i → |l h (s j) - a| ≤ ε s := by
            intro i
            rcases (hp0 i).lt_or_eq with hpos | hzero
            · refine ⟨(∫ z, ind i z * l h z ∂μ) / p i, ?_, ?_, ?_, ?_⟩
              · exact div_nonneg (hIbd i).1 (hp0 i)
              · rw [div_le_iff₀ hpos]; exact (hIbd i).2
              · field_simp
              · intro j hj hsj
                have e : l h (s j) * p i - ∫ z, ind i z * l h z ∂μ =
                    ∫ z, ind i z * (l h (s j) - l h z) ∂μ := by
                  have : (fun z => ind i z * (l h (s j) - l h z)) =
                      fun z => l h (s j) * ind i z - ind i z * l h z := by funext z; ring
                  rw [this, integral_sub ((hindint i).const_mul _) (hlint i), integral_const_mul]
                have hptw : ∀ z, |ind i z * (l h (s j) - l h z)| ≤ ε s * ind i z := by
                  intro z
                  by_cases hz : z ∈ C i
                  · have h1 : ind i z = 1 := by simp only [hind_def, Set.indicator_of_mem hz]
                    rw [h1, one_mul, mul_one]
                    exact hSr j hj z i hsj hz
                  · have h0 : ind i z = 0 := by simp only [hind_def, Set.indicator_of_notMem hz]
                    rw [h0]; simp
                have hint2 : Integrable (fun z => ind i z * (l h (s j) - l h z)) μ := by
                  have : (fun z => ind i z * (l h (s j) - l h z)) =
                      fun z => l h (s j) * ind i z - ind i z * l h z := by funext z; ring
                  rw [this]; exact ((hindint i).const_mul _).sub (hlint i)
                have key : |l h (s j) * p i - ∫ z, ind i z * l h z ∂μ| ≤ ε s * p i := by
                  rw [e, abs_le]
                  have hpe : ε s * p i = ∫ z, ε s * ind i z ∂μ := by
                    show ε s * ∫ z, ind i z ∂μ = _
                    rw [integral_const_mul]
                  constructor
                  · rw [hpe, ← integral_neg]
                    apply integral_mono ((hindint i).const_mul _).neg hint2
                    intro z; have := hptw z; rw [abs_le] at this; simp only [Pi.neg_apply]; linarith [this.1]
                  · rw [hpe]
                    apply integral_mono hint2 ((hindint i).const_mul _)
                    intro z; have := hptw z; rw [abs_le] at this; simp only; linarith [this.2]
                rw [show l h (s j) - (∫ z, ind i z * l h z ∂μ) / p i =
                    (l h (s j) * p i - ∫ z, ind i z * l h z ∂μ) / p i by field_simp,
                  abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
                exact key
            · have hI0 : ∫ z, ind i z * l h z ∂μ = 0 := by
                apply le_antisymm _ (hIbd i).1
                have := (hIbd i).2; rw [← hzero, mul_zero] at this; exact this
              by_cases hj0 : ∃ j ∈ S, s j ∈ C i
              · obtain ⟨j0, hj0S, hj0C⟩ := hj0
                refine ⟨l h (s j0), (hl_bound _ _).1, (hl_bound _ _).2, by rw [← hzero, hI0, mul_zero], ?_⟩
                intro j hj hsj
                rw [abs_sub_comm]; exact hSr j0 hj0S (s j) i hj0C hsj
              · push_neg at hj0
                refine ⟨0, le_refl _, hM, by rw [← hzero, hI0, mul_zero], ?_⟩
                intro j hj hsj; exact absurd hsj (hj0 j hj)
          choose a ha0 haM haI har using hex
          have hL : expectedLoss μ l h = ∑ i, a i * p i := by
            have hpt : ∀ z, l h z = ∑ i, ind i z * l h z := by
              intro z; simp [hind]
            calc expectedLoss μ l h = ∫ z, l h z ∂μ := rfl
              _ = ∫ z, ∑ i, ind i z * l h z ∂μ := by congr 1; funext z; exact hpt z
              _ = ∑ i, ∫ z, ind i z * l h z ∂μ := integral_finset_sum _ (fun i _ => hlint i)
              _ = ∑ i, a i * p i := Finset.sum_congr rfl (fun i _ => (haI i).symm)
          have hj : ∀ j, ∑ i, a i * ind i (s j) = a (c (s j)) := by intro j; simp [hind]
          have hsplit : ∑ i, a i * d i s = ∑ i, a i * p i - (1 / (n : ℝ)) * ∑ j, a (c (s j)) := by
            have : ∑ i, a i * ((1 / (n:ℝ)) * ∑ j, ind i (s j)) = (1 / (n:ℝ)) * ∑ j, a (c (s j)) := by
              simp_rw [← hj, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
            rw [← this, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun i _ => by simp only [hd_def]; ring)
          have hemp : empiricalLoss l h s = (1 / (n : ℝ)) * ∑ j, l h (s j) := rfl
          have hdiff : expectedLoss μ l h - empiricalLoss l h s =
              ∑ i, a i * d i s + (1 / (n : ℝ)) * ∑ j, (a (c (s j)) - l h (s j)) := by
            rw [hL, hemp, hsplit, Finset.sum_sub_distrib]; ring
          have hT1 : |∑ i, a i * d i s| ≤ M * t := by
            have hup : ∑ i, a i * d i s ≤ M * ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ d i s), d i s := by
              rw [Finset.sum_filter, Finset.mul_sum]
              apply Finset.sum_le_sum; intro i _
              split_ifs with hdi
              · exact mul_le_mul_of_nonneg_right (haM i) hdi
              · push_neg at hdi; nlinarith [ha0 i]
            have hlo : M * ∑ i ∈ Finset.univ.filter (fun i => d i s ≤ 0), d i s ≤ ∑ i, a i * d i s := by
              rw [Finset.sum_filter, Finset.mul_sum]
              apply Finset.sum_le_sum; intro i _
              split_ifs with hdi
              · exact mul_le_mul_of_nonpos_right (haM i) hdi
              · push_neg at hdi; nlinarith [ha0 i]
            have g1 := (hgood (Finset.univ.filter (fun i => 0 ≤ d i s))).1
            have g2 := (hgood (Finset.univ.filter (fun i => d i s ≤ 0))).2
            rw [abs_le]
            constructor
            · nlinarith [mul_le_mul_of_nonneg_left g2.le hM]
            · nlinarith [mul_le_mul_of_nonneg_left g1.le hM]
          have hT2 : |∑ j, (a (c (s j)) - l h (s j))| ≤ n * M + nhat s * (ε s - M) := by
            have hpt2 : ∀ j, |a (c (s j)) - l h (s j)| ≤ M + (if j ∈ S then ε s - M else 0) := by
              intro j
              split_ifs with hjS
              · have := har (c (s j)) j hjS (hc (s j))
                rw [abs_sub_comm] at this; linarith
              · rw [abs_le]; have := ha0 (c (s j)); have := haM (c (s j)); have := hl_bound h (s j)
                constructor <;> linarith
            calc |∑ j, (a (c (s j)) - l h (s j))| ≤ ∑ j, |a (c (s j)) - l h (s j)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j, (M + (if j ∈ S then ε s - M else 0)) := Finset.sum_le_sum (fun j _ => hpt2 j)
              _ = n * M + nhat s * (ε s - M) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, hSc]
                simp
          rw [hdiff]
          calc |∑ i, a i * d i s + (1 / (n : ℝ)) * ∑ j, (a (c (s j)) - l h (s j))|
              ≤ |∑ i, a i * d i s| + |(1 / (n : ℝ)) * ∑ j, (a (c (s j)) - l h (s j))| := abs_add_le _ _
            _ ≤ M * t + (1 / (n : ℝ)) * (n * M + nhat s * (ε s - M)) := by
                rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / n)]
                have : 0 < 1 / (n : ℝ) := by positivity
                nlinarith [mul_le_mul_of_nonneg_left hT2 this.le]
            _ = ((nhat s : ℝ) / (n : ℝ)) * ε s + M * (((n : ℝ) - (nhat s : ℝ)) / (n : ℝ) + t) := by
                field_simp
                ring
        -- probabilistic part
        have hprob : δ < 1 → P.real {s | ∃ B : Finset (Fin K), t ≤ ∑ i ∈ B, d i s ∨ t ≤ -(∑ i ∈ B, d i s)} ≤ δ := by
          intro hδ1
          have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ).mpr hδ1)
          have hZ : Nonempty Z := by
            by_contra hne
            rw [not_nonempty_iff] at hne
            have := measure_univ (μ := μ)
            rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at this
            exact zero_ne_one this
          obtain ⟨z0⟩ := hZ
          have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by intro h; subst h; exact (c z0).elim0)
          have hH : ∀ (a : ℝ) (g : Z → ℝ), Measurable g → (∀ z, g z ∈ Set.Icc a (a + 1)) → ∀ x : ℝ, 0 ≤ x →
              P.real {s | x ≤ ∑ j, (g (s j) - ∫ z, g z ∂μ)} ≤ Real.exp (-2 * x ^ 2 / n) := by
            intro a g hg hga x hx
            have hindep : ProbabilityTheory.iIndepFun
                (fun (j : Fin n) (s : Fin n → Z) => (fun z => g z - ∫ z, g z ∂μ) (s j)) P :=
              ProbabilityTheory.iIndepFun_pi (fun j => (hg.sub_const _).aemeasurable)
            have hsg : ∀ j ∈ (Finset.univ : Finset (Fin n)), ProbabilityTheory.HasSubgaussianMGF
                (fun s : Fin n → Z => (fun z => g z - ∫ z, g z ∂μ) (s j)) ((‖(a+1) - a‖₊ / 2) ^ 2) P := by
              intro j _
              have hmeas : Measurable (fun s : Fin n → Z => g (s j)) := hg.comp (measurable_pi_apply j)
              have h1 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P)
                (X := fun s : Fin n → Z => g (s j)) (a := a) (b := a + 1) hmeas.aemeasurable
                (Filter.Eventually.of_forall fun s => hga (s j))
              have h2 : ∫ s, g (s j) ∂P = ∫ z, g z ∂μ := by
                have hmp := measurePreserving_eval (fun _ : Fin n => μ) j
                conv_rhs => rw [← hmp.map_eq]
                rw [integral_map (measurable_pi_apply j).aemeasurable
                  (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)]
              rw [h2] at h1
              exact h1
            have := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsg hx
            refine this.trans (le_of_eq ?_)
            congr 1
            have : (‖(a + 1) - a‖₊ : NNReal) = 1 := by simp
            rw [this]
            push_cast
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
          set g : Finset (Fin K) × Bool → Z → ℝ := fun Bb z => (if Bb.2 then 1 else -1) * ∑ i ∈ Bb.1, ind i z
            with hg_def
          have hf01 : ∀ (B : Finset (Fin K)) z, 0 ≤ ∑ i ∈ B, ind i z ∧ ∑ i ∈ B, ind i z ≤ 1 := by
            intro B z
            simp only [hind, Finset.sum_ite_eq']
            split_ifs <;> norm_num
          have hgid : ∀ Bb s, ∑ j, (g Bb (s j) - ∫ z, g Bb z ∂μ) =
              (if Bb.2 then -1 else 1) * ((n : ℝ) * ∑ i ∈ Bb.1, d i s) := by
            intro Bb s
            have hI : ∫ z, g Bb z ∂μ = (if Bb.2 then 1 else -1) * ∑ i ∈ Bb.1, p i := by
              simp only [hg_def]
              rw [integral_const_mul, integral_finset_sum]
              intro i _
              exact hint _ (hind_meas i) 1 (fun z => by rw [abs_le]; constructor <;> linarith [hind01 i z])
            rw [hI]
            simp only [hg_def, hd_def]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
            field_simp
            split_ifs <;> ring
          have hsub : {s | ∃ B : Finset (Fin K), t ≤ ∑ i ∈ B, d i s ∨ t ≤ -(∑ i ∈ B, d i s)} ⊆
              ⋃ Bb : Finset (Fin K) × Bool, {s | (n : ℝ) * t ≤ ∑ j, (g Bb (s j) - ∫ z, g Bb z ∂μ)} := by
            intro s hs
            obtain ⟨B, hB | hB⟩ := hs
            · refine Set.mem_iUnion.mpr ⟨(B, false), ?_⟩
              simp only [Set.mem_setOf_eq]
              rw [hgid]
              simp only [Bool.false_eq_true, if_false, one_mul]
              exact mul_le_mul_of_nonneg_left hB hnR.le
            · refine Set.mem_iUnion.mpr ⟨(B, true), ?_⟩
              simp only [Set.mem_setOf_eq]
              rw [hgid]
              simp only [if_true]
              nlinarith
          have hsq : (n : ℝ) * t ^ 2 = 2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ) := by
            rw [ht, Real.sq_sqrt (by positivity)]
            field_simp
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
          have hnum : (2 : ℝ) ^ K * 2 * Real.exp (-2 * ((n : ℝ) * t) ^ 2 / n) ≤ δ := by
            have e1 : -2 * ((n : ℝ) * t) ^ 2 / n = -2 * ((n : ℝ) * t ^ 2) := by
              field_simp
            rw [e1, hsq]
            have e2 : Real.exp (-2 * (2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ))) ≤
                Real.exp (-(Real.log (2 ^ K) + Real.log 2 + Real.log (1 / δ))) := by
              apply Real.exp_le_exp.mpr
              rw [Real.log_pow]
              nlinarith
            have e3 : Real.exp (-(Real.log (2 ^ K) + Real.log 2 + Real.log (1 / δ))) =
                ((2 : ℝ) ^ K)⁻¹ * 2⁻¹ * δ := by
              rw [Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
                Real.exp_log (by norm_num), Real.exp_log (by positivity)]
              field_simp
            calc (2 : ℝ) ^ K * 2 * Real.exp (-2 * (2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)))
                ≤ (2 : ℝ) ^ K * 2 * (((2 : ℝ) ^ K)⁻¹ * 2⁻¹ * δ) := by
                  rw [← e3]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
              _ = δ := by field_simp
          calc P.real {s | ∃ B : Finset (Fin K), t ≤ ∑ i ∈ B, d i s ∨ t ≤ -(∑ i ∈ B, d i s)}
              ≤ P.real (⋃ Bb : Finset (Fin K) × Bool,
                  {s | (n : ℝ) * t ≤ ∑ j, (g Bb (s j) - ∫ z, g Bb z ∂μ)}) := measureReal_mono hsub
            _ ≤ ∑ Bb : Finset (Fin K) × Bool,
                  P.real {s | (n : ℝ) * t ≤ ∑ j, (g Bb (s j) - ∫ z, g Bb z ∂μ)} :=
                measureReal_iUnion_fintype_le _
            _ ≤ ∑ Bb : Finset (Fin K) × Bool, Real.exp (-2 * ((n : ℝ) * t) ^ 2 / n) := by
                apply Finset.sum_le_sum
                intro Bb _
                apply hH (if Bb.2 then 0 else -1) (g Bb)
                · exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hind_meas i)
                · intro z
                  obtain ⟨h0, h1⟩ := hf01 Bb.1 z
                  simp only [hg_def, Set.mem_Icc]
                  split_ifs <;> constructor <;> linarith
                · exact mul_nonneg hnR.le (Real.sqrt_nonneg _)
            _ = (2 : ℝ) ^ K * 2 * Real.exp (-2 * ((n : ℝ) * t) ^ 2 / n) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_finset,
                  Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
                push_cast; ring
            _ ≤ δ := hnum
        by_cases hδ1 : 1 ≤ δ
        · calc P _ ≤ 1 := prob_le_one
            _ = ENNReal.ofReal 1 := by simp
            _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hδ1
        · push_neg at hδ1
          have hsub : {s : Fin n → Z | ¬
            (|expectedLoss μ l (A s) - empiricalLoss l (A s) s| ≤
              ((nhat s : ℝ) / (n : ℝ)) * ε s + M *
                (((n : ℝ) - (nhat s : ℝ)) / (n : ℝ) + t))} ⊆
              {s | ∃ B : Finset (Fin K), t ≤ ∑ i ∈ B, d i s ∨ t ≤ -(∑ i ∈ B, d i s)} := by
            intro s hs
            by_contra hcon
            apply hs
            apply hdet
            intro B
            simp only [Set.mem_setOf_eq, not_exists, not_or, not_le] at hcon
            exact hcon B
          refine (measure_mono hsub).trans ?_
          rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
          exact hprob hδ1

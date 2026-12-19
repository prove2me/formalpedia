-- Prove2me | solution 1 for DynThreshRD.sparse_group_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:28:13.168239+00:00
-- url     : https://prove2.me/submissions/8a6f7ee9-42c0-42f8-874e-289104eb25fa

import Theorems.hex_98.hex_49.Thm_DynThreshRD_sparse_group_moments
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Topology
noncomputable section
section
variable {M : Model} {c : ℝ}
private def avg {n : ℕ} (g : (ℕ → Obs) → ℝ) (D : Sample n) : ℝ := (1 / (n : ℝ)) * ∑ i, g (D i)
private lemma integrable_avg {n : ℕ} (g : (ℕ → Obs) → ℝ) (hg : Integrable g (law M c)) :
    Integrable (avg g) (sampleLaw M c n) := by
  unfold avg sampleLaw
  exact (integrable_finset_sum _ fun i _ => integrable_comp_eval hg).const_mul _
private lemma integral_avg {n : ℕ} (hn : 0 < n) (g : (ℕ → Obs) → ℝ) (hg : Integrable g (law M c)) :
    ∫ D, avg g D ∂(sampleLaw M c n) = ∫ ω, g ω ∂(law M c) := by
  unfold avg sampleLaw
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => integrable_comp_eval hg)]
  rw [Finset.sum_congr rfl fun i _ =>
    integral_comp_eval (μ := fun _ : Fin n => law M c) (i := i) hg.aestronglyMeasurable]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
private lemma variance_avg {n : ℕ} (g : (ℕ → Obs) → ℝ) (hg : MemLp g 2 (law M c)) :
    variance (avg g) (sampleLaw M c n) = variance g (law M c) / n := by
  have e : avg g = fun D : Sample n => (1 / (n : ℝ)) * (∑ i : Fin n, fun ω : Sample n => g (ω i)) D := by
    ext D; simp [avg, Finset.sum_apply]
  rw [e, variance_const_mul]
  unfold sampleLaw
  rw [variance_sum_pi (fun _ => hg)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
private lemma memLp_avg {n : ℕ} (g : (ℕ → Obs) → ℝ) (hg : MemLp g 2 (law M c)) :
    MemLp (avg g) 2 (sampleLaw M c n) := by
  unfold sampleLaw
  have hs : MemLp (fun D : Sample n => ∑ i, g (D i)) 2 (Measure.pi fun _ : Fin n => law M c) :=
    memLp_finsetSum _ fun i _ =>
      MemLp.comp_measurePreserving hg (measurePreserving_eval (fun _ : Fin n => law M c) i)
  exact hs.const_mul (1 / (n : ℝ))
end
private lemma ep (k : ℕ) : 0 < epoch k := by cases k <;> simp [epoch]
private lemma estr : StrictMono epoch := by
  apply strictMono_nat_of_lt_succ
  intro k
  change epoch k < 2^(6*epoch k)
  exact (Nat.lt_two_pow_self (n := epoch k)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
private lemma width0 : Tendsto (fun k => width (epoch k)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp estr.tendsto_atTop
private lemma size_eq (k : ℕ) : (size k : ℝ) = (width (epoch k)^5)⁻¹ := by
  simp [size,width,← pow_mul,Nat.mul_comm (epoch k) 5]
theorem solution (b : Bool) (i : Option (Fin 3)) :
    ConvInProb (fun k => sampleLaw model 0 (size k)) (fun k D => empiricalMoment D (epoch k) b i) (groupMoment b i) := by
  intro ε hε
  let C : ℝ := (if b then 1/4 else 1/2) * ∫ u, profile b u * (triangle u * mult i u)^2
  have lim : Tendsto (fun k => ENNReal.ofReal (C * width (epoch k)^2 / ε^2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    simpa using ((width0.pow 2).const_mul C).div_const (ε^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le) fun k => ?_
  let t := epoch k
  let g := unitMoment t b i
  obtain ⟨mm,hi,hmean,hsq⟩ := sparse_group_moments t ⟨k,rfl⟩ b i
  have hg : MemLp g 2 (law model 0) := (memLp_two_iff_integrable_sq mm.aestronglyMeasurable).2 hi
  have hN : 0 < size k := pow_pos (by decide) _
  have hh : 0 < width t := pow_pos (by norm_num) _
  have hm : (∫ D, avg g D ∂sampleLaw model 0 (size k)) = groupMoment b i :=
    (integral_avg hN g (hg.integrable one_le_two)).trans hmean
  change sampleLaw model 0 (size k) {D | ε ≤ |avg g D - groupMoment b i|} ≤ _
  rw [← hm]
  apply (meas_ge_le_variance_div_sq (memLp_avg _ hg) hε).trans
  apply ENNReal.ofReal_le_ofReal
  rw [variance_avg _ hg,size_eq]
  have hv : variance g (law model 0) ≤ C / width t^3 :=
    (variance_le_expectation_sq mm.aestronglyMeasurable).trans (by simpa only [Pi.pow_apply] using hsq.le)
  dsimp only [t] at hv hh ⊢
  rw [div_inv_eq_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ (C / width (epoch k)^3) * width (epoch k)^5 := mul_le_mul_of_nonneg_right hv (pow_nonneg hh.le _)
    _ = _ := by field_simp [hh.ne'] <;> ring

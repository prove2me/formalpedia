-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_complexity_l2p_ball_linear_class
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:27:38.595959+00:00
-- url     : https://prove2.me/submissions/9e2f3a01-a328-46e2-949d-08930e03f3ee

import Mathlib

open MeasureTheory ProbabilityTheory Real Finset

namespace LDZGAux

lemma second_moment : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [h0] at hv
  simpa [sq] using hv

lemma cov {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ v : ι → ℝ, v i * v j ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  classical
  have e : (fun v : ι → ℝ => v i * v j) = fun v => ∏ k, (fun k (x : ℝ) =>
      (if k = i then x else 1) * (if k = j then x else 1)) k (v k) := by
    funext v
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, Finset.prod_ite_eq' Finset.univ j]
    simp
  have hp := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun k (x : ℝ) => (if k = i then x else 1) * (if k = j then x else 1))
    (μ := fun _ : ι => gaussianReal 0 1)
  rw [e, hp]
  split_ifs with hij
  · subst hij
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = i
    · subst hk; simp only [if_true]; exact second_moment
    · simp [hk]
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hji : ¬ i = j := hij
    simp only [if_true, hji, if_false, mul_one]
    exact integral_id_gaussianReal

lemma isometry {ι : Type} [Fintype ι] (a : ι → ℝ) :
    ∫ v : ι → ℝ, (∑ i, a i * v i) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∑ i, a i ^ 2 := by
  classical
  have hint : ∀ i j : ι, Integrable (fun v : ι → ℝ => a i * a j * (v i * v j))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    intro i j
    apply Integrable.const_mul
    have h2 : MemLp (fun v : ι → ℝ => v i) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
    have h2' : MemLp (fun v : ι → ℝ => v j) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
    exact h2.integrable_mul h2'
  have e : (fun v : ι → ℝ => (∑ i, a i * v i) ^ 2) =
      fun v => ∑ i, ∑ j, a i * a j * (v i * v j) := by
    funext v; rw [sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp_rw [integral_const_mul, cov]
  simp [sq]


lemma lin_memLp {ι : Type} [Fintype ι] (a : ι → ℝ) :
    MemLp (fun v : ι → ℝ => ∑ i, a i * v i) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have e : (fun v : ι → ℝ => ∑ i, a i * v i) = ∑ i, fun v : ι → ℝ => a i * v i := by
    funext v; simp
  rw [e]
  exact memLp_finsetSum' _ fun i _ =>
    ((memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)).const_mul (a i)

lemma sqrt_le_amgm (Y s : ℝ) (hY : 0 ≤ Y) (hs : 0 < s) : Real.sqrt Y ≤ (Y / s + s) / 2 := by
  have h1 := Real.sq_sqrt hY
  have h2 : 0 ≤ (Real.sqrt Y - s) ^ 2 := sq_nonneg _
  rw [div_add' _ _ _ hs.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith

lemma power_mean (c : ℕ) (a : Fin c → ℝ) (ha : ∀ j, 0 ≤ a j) (q : ℝ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (∑ j, a j ^ q) ^ (1 / q) ≤ (c : ℝ) ^ (1 / q - 1 / 2) * Real.sqrt (∑ j, a j ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hr : 1 ≤ 2 / q := by rw [le_div_iff₀ hq0]; linarith
  have key := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ) (f := fun j => a j ^ q) hr
    (fun j _ => Real.rpow_nonneg (ha j) _)
  simp only [card_univ, Fintype.card_fin] at key
  have e2 : ∀ j, (a j ^ q) ^ (2 / q) = a j ^ 2 := by
    intro j
    rw [← Real.rpow_mul (ha j), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  simp_rw [e2] at key
  have hS : 0 ≤ ∑ j, a j ^ q := sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  have hS2 : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have := Real.rpow_le_rpow (Real.rpow_nonneg hS _) key (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul hS, Real.mul_rpow (Real.rpow_nonneg hc0 _) hS2, ← Real.rpow_mul hc0,
    ← Real.sqrt_eq_rpow] at this
  convert this using 2 <;> ring

end LDZGAux

open LDZGAux

theorem solution {n c d : ℕ} (hc : 1 ≤ c) (x : Fin n → EuclideanSpace ℝ (Fin d)) (p Λ : ℝ)
    (hp : 2 ≤ p) (hΛ : 0 ≤ Λ) :
    ∫ ω, (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
        ∑ i, ∑ j, ω (i, j) * inner ℝ (w.1 j) (x i))
        ∂(Measure.pi fun _ : Fin n × Fin c => gaussianReal 0 1) ≤
      Λ * (c : ℝ) ^ (1 - 1 / p) * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
  set q : ℝ := p / (p - 1) with hqdef
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have h1q : 1 / q = 1 - 1 / p := by
    have : p - 1 ≠ 0 := by linarith
    have : p ≠ 0 := hp0.ne'
    simp only [q]; field_simp
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  have hq2 : q ≤ 2 := by
    simp only [q]; rw [div_le_iff₀ (by linarith)]; linarith
  set μ := Measure.pi fun _ : Fin n × Fin c => gaussianReal 0 1 with hμ
  let v : (Fin n × Fin c → ℝ) → Fin c → EuclideanSpace ℝ (Fin d) := fun ω j => ∑ i, ω (i, j) • x i
  let Y : (Fin n × Fin c → ℝ) → ℝ := fun ω => ∑ j, ‖v ω j‖ ^ 2
  let K : ℝ := Λ * (c : ℝ) ^ (1 / q - 1 / 2)
  have hK : 0 ≤ K := mul_nonneg hΛ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- pointwise identity and bound
  have hval : ∀ ω (w : Fin c → EuclideanSpace ℝ (Fin d)),
      ∑ i, ∑ j, ω (i, j) * inner ℝ (w j) (x i) = ∑ j, inner ℝ (w j) (v ω j) := by
    intro ω w
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [v, inner_sum, inner_smul_right]
  have hbound : ∀ ω (w : Fin c → EuclideanSpace ℝ (Fin d)), (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ →
      ∑ i, ∑ j, ω (i, j) * inner ℝ (w j) (x i) ≤ K * Real.sqrt (Y ω) := by
    intro ω w hw
    rw [hval]
    calc ∑ j, inner ℝ (w j) (v ω j) ≤ ∑ j, ‖w j‖ * ‖v ω j‖ :=
          sum_le_sum fun j _ => real_inner_le_norm _ _
      _ ≤ (∑ j, ‖w j‖ ^ p) ^ (1 / p) * (∑ j, ‖v ω j‖ ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (fun j _ => norm_nonneg _)
            (fun j _ => norm_nonneg _)
      _ ≤ Λ * ((c : ℝ) ^ (1 / q - 1 / 2) * Real.sqrt (Y ω)) := by
          apply mul_le_mul hw (power_mean c _ (fun j => norm_nonneg _) q hq1 hq2)
            (Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) _) hΛ
      _ = K * Real.sqrt (Y ω) := by ring
  have hne : Nonempty {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ} :=
    ⟨⟨0, by simp [Real.zero_rpow hp0.ne', Real.zero_rpow (one_div_pos.2 hp0).ne', Real.zero_rpow (inv_pos.2 hp0).ne', hΛ]⟩⟩
  have hsup_le : ∀ ω, (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
        ∑ i, ∑ j, ω (i, j) * inner ℝ (w.1 j) (x i)) ≤ K * Real.sqrt (Y ω) :=
    fun ω => ciSup_le fun w => hbound ω w.1 w.2
  have hsup_nonneg : ∀ ω : Fin n × Fin c → ℝ, 0 ≤ (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
        ∑ i, ∑ j, ω (i, j) * inner ℝ (w.1 j) (x i)) := by
    intro ω
    obtain ⟨w0⟩ := hne
    have hbdd : BddAbove (Set.range fun w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ} =>
        ∑ i, ∑ j, ω (i, j) * inner ℝ (w.1 j) (x i)) :=
      ⟨K * Real.sqrt (Y ω), Set.forall_mem_range.2 fun w => hbound ω w.1 w.2⟩
    refine le_ciSup_of_le hbdd ⟨0, by simp [Real.zero_rpow hp0.ne', Real.zero_rpow (one_div_pos.2 hp0).ne', Real.zero_rpow (inv_pos.2 hp0).ne', hΛ]⟩ ?_
    simp
  -- second moment of Y
  have hcoord : ∀ ω j (k : Fin d), (v ω j) k = ∑ ij : Fin n × Fin c,
      (if ij.2 = j then x ij.1 k else 0) * ω ij := by
    intro ω j k
    simp only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp [ite_mul, sum_ite_eq', mul_comm]
  have hYeq : ∀ ω, Y ω = ∑ j, ∑ k : Fin d, (∑ ij : Fin n × Fin c,
      (if ij.2 = j then x ij.1 k else 0) * ω ij) ^ 2 := by
    intro ω
    refine sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs, hcoord]
  have hYint : Integrable Y μ := by
    have : Y = fun ω => ∑ j, ∑ k : Fin d, (∑ ij : Fin n × Fin c,
        (if ij.2 = j then x ij.1 k else 0) * ω ij) ^ 2 := funext hYeq
    rw [this]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (lin_memLp _).integrable_sq
  have hYmean : ∫ ω, Y ω ∂μ = c * ∑ i, ‖x i‖ ^ 2 := by
    simp_rw [hYeq]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (lin_memLp _).integrable_sq]
    have : ∀ j : Fin c, ∫ ω, ∑ k : Fin d, (∑ ij : Fin n × Fin c,
        (if ij.2 = j then x ij.1 k else 0) * ω ij) ^ 2 ∂μ = ∑ i, ‖x i‖ ^ 2 := by
      intro j
      rw [integral_finsetSum _ fun k _ => (lin_memLp _).integrable_sq]
      simp only [isometry]
      have e1 : ∀ k : Fin d, ∑ ij : Fin n × Fin c, (if ij.2 = j then x ij.1 k else 0) ^ 2 =
          ∑ i, (x i k) ^ 2 := by
        intro k; rw [Fintype.sum_prod_type]; refine sum_congr rfl fun i _ => ?_; simp [ite_pow]
      rw [sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [sum_congr rfl fun j _ => this j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hYnn : ∀ ω, 0 ≤ Y ω := fun ω => sum_nonneg fun j _ => sq_nonneg _
  have hRcont : Continuous fun ω => Real.sqrt (Y ω) := by
    simp only [Y, v]; fun_prop
  have hRint : Integrable (fun ω => Real.sqrt (Y ω)) μ := by
    refine Integrable.mono' ((hYint.add (integrable_const 1)).div_const 2)
      hRcont.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := sqrt_le_amgm (Y ω) 1 (hYnn ω) one_pos
    simpa using this
  have hRmean : ∀ s : ℝ, 0 < s → ∫ ω, Real.sqrt (Y ω) ∂μ ≤ (c * ∑ i, ‖x i‖ ^ 2) / s / 2 + s / 2 := by
    intro s hs
    have h : ∫ ω, Real.sqrt (Y ω) ∂μ ≤ ∫ ω, (Y ω / s + s) / 2 ∂μ :=
      integral_mono hRint ((hYint.div_const s |>.add (integrable_const s)).div_const 2)
        (fun ω => sqrt_le_amgm (Y ω) s (hYnn ω) hs)
    rw [integral_div, integral_add (hYint.div_const s) (integrable_const s), integral_div, hYmean,
      integral_const] at h
    have hμ1 : μ.real Set.univ = 1 := by simp [hμ]
    rw [hμ1, one_smul] at h
    linarith
  set A := ∑ i, ‖x i‖ ^ 2 with hA
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => sq_nonneg _
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hRle : ∫ ω, Real.sqrt (Y ω) ∂μ ≤ Real.sqrt (c * A) := by
    rcases hA0.lt_or_eq with hpos | hzero
    · have hs : 0 < Real.sqrt (c * A) := Real.sqrt_pos.2 (mul_pos hc0 hpos)
      have := hRmean _ hs
      have e : c * A / Real.sqrt (c * A) = Real.sqrt (c * A) := by
        rw [div_eq_iff hs.ne', Real.mul_self_sqrt (mul_pos hc0 hpos).le]
      linarith
    · rw [← hzero, mul_zero, Real.sqrt_zero]
      by_contra hcon
      push Not at hcon
      have := hRmean _ hcon
      rw [← hzero, mul_zero, zero_div, zero_div, zero_add] at this
      linarith
  calc ∫ ω, (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
        ∑ i, ∑ j, ω (i, j) * inner ℝ (w.1 j) (x i)) ∂μ
      ≤ ∫ ω, K * Real.sqrt (Y ω) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ hsup_nonneg) (hRint.const_mul K) (ae_of_all _ hsup_le)
    _ = K * ∫ ω, Real.sqrt (Y ω) ∂μ := integral_const_mul _ _
    _ ≤ K * Real.sqrt (c * A) := mul_le_mul_of_nonneg_left hRle hK
    _ = Λ * (c : ℝ) ^ (1 - 1 / p) * Real.sqrt A := by
        simp only [K]
        rw [Real.sqrt_mul hc0.le, Real.sqrt_eq_rpow, h1q]
        have : (c : ℝ) ^ (1 - 1 / p - 1 / 2) * (c : ℝ) ^ (1 / 2 : ℝ) = (c : ℝ) ^ (1 - 1 / p) := by
          rw [← Real.rpow_add hc0]; ring_nf
        rw [← this]; ring

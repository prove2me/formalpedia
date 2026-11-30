-- Prove2me | solution 1 for ListReplicableBias.LowerBound.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:45:40.380035+00:00
-- url     : https://prove2.me/submissions/bfd5e9fc-c1ff-4638-ace2-41c7d8a686d8

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal

open ListReplicableBias.LowerBound

namespace LRBForkB

lemma prefix_snoc_castSucc {N : ℕ} (y : Fin N → Bool) (b : Bool) (t : Fin N) :
    historyPrefix (Fin.snoc (α := fun _ => Bool) y b) t.castSucc = historyPrefix y t := by
  funext s
  simp only [historyPrefix]
  have : (⟨s.val, lt_trans s.isLt t.castSucc.isLt⟩ : Fin (N+1)) =
      Fin.castSucc ⟨s.val, lt_trans s.isLt t.isLt⟩ := rfl
  rw [this, Fin.snoc_castSucc]

lemma prefix_snoc_last {N : ℕ} (y : Fin N → Bool) (b : Bool) :
    historyPrefix (Fin.snoc (α := fun _ => Bool) y b) (Fin.last N) = y := by
  funext s
  simp only [historyPrefix]
  have : (⟨s.val, lt_trans s.isLt (Fin.last N).isLt⟩ : Fin (N+1)) =
      Fin.castSucc s := rfl
  rw [this, Fin.snoc_castSucc]

theorem adaptive_sum_le (K : ℝ) (hK : 0 ≤ K) : ∀ (N : ℕ)
    (g : (t : Fin N) → (Fin t.val → Bool) → Bool → ℝ),
    (∀ t h b, 0 ≤ g t h b) → (∀ t h, ∑ b, g t h b ≤ K) →
    ∑ x : Fin N → Bool, ∏ t, g t (historyPrefix x t) (x t) ≤ K ^ N := by
  intro N
  induction N with
  | zero => intro g _ _; simp
  | succ N ih =>
    intro g hg hs
    let e : Bool × (Fin N → Bool) ≃ (Fin (N+1) → Bool) := Fin.snocEquiv (fun _ => Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have key : ∀ y : Fin N → Bool, ∑ b : Bool,
        ∏ t, g t (historyPrefix (e (b, y)) t) (e (b, y) t) =
        (∏ t : Fin N, g t.castSucc (historyPrefix y t) (y t)) *
          ∑ b, g (Fin.last N) y b := by
      intro y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl (fun t _ => ?_)
        simp only [e, Fin.snocEquiv, Equiv.coe_fn_mk]
        rw [prefix_snoc_castSucc, Fin.snoc_castSucc]
      · simp only [e, Fin.snocEquiv, Equiv.coe_fn_mk]
        rw [prefix_snoc_last, Fin.snoc_last]
    simp_rw [key]
    calc ∑ y : Fin N → Bool, (∏ t : Fin N, g t.castSucc (historyPrefix y t) (y t)) *
          ∑ b, g (Fin.last N) y b
        ≤ ∑ y : Fin N → Bool, (∏ t : Fin N, g t.castSucc (historyPrefix y t) (y t)) * K := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          exact mul_le_mul_of_nonneg_left (hs _ _)
            (Finset.prod_nonneg (fun t _ => hg _ _ _))
      _ = (∑ y : Fin N → Bool, ∏ t : Fin N, g t.castSucc (historyPrefix y t) (y t)) * K := by
          rw [Finset.sum_mul]
      _ ≤ K ^ N * K := by
          refine mul_le_mul_of_nonneg_right ?_ hK
          exact ih (fun t => g t.castSucc) (fun t h b => hg _ _ _) (fun t h => hs _ _)
      _ = K ^ (N+1) := by ring


lemma pathWeight_measurable {d N : ℕ} (A : SamplingAlgorithm d N) (p : Fin d → ℝ) :
    Measurable (fun z : A.Ω × (Fin N → Bool) => pathWeight A p z) := by
  apply measurable_from_prod_countable_left
  intro x
  simp only [pathWeight]
  refine Finset.measurable_prod _ (fun t _ => ?_)
  have h1 := A.choose_measurable t (historyPrefix x t)
  exact (measurable_of_finite (fun i : Fin d => bernMass (p i) (x t))).comp h1

lemma bern_nonneg (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (b : Bool) : 0 ≤ bernMass a b := by
  cases b <;> simp [bernMass] <;> linarith [ha.1, ha.2]

lemma bern_pos (a : ℝ) (ha : 1/4 ≤ a ∧ a ≤ 3/4) (b : Bool) : 0 < bernMass a b := by
  cases b <;> simp [bernMass] <;> linarith [ha.1, ha.2]

lemma step_bound (a c D : ℝ) (ha : 1/4 ≤ a ∧ a ≤ 3/4) (hD : |a - c| ≤ D) :
    ∑ b : Bool, bernMass c b ^ 2 / bernMass a b ≤ Real.exp ((16/3 : ℝ) * D ^ 2) := by
  obtain ⟨h1, h2⟩ := ha
  have h1p : (1 - a) ≠ 0 := by linarith
  have ha0 : a ≠ 0 := by linarith
  have hid : (∑ x : Bool, bernMass c x ^ 2 / bernMass a x) =
      1 + (a - c) ^ 2 / (a * (1 - a)) := by
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, bernMass, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring
  rw [hid]
  have hpp : 0 < a * (1 - a) := by nlinarith
  have hsq : (a - c) ^ 2 ≤ D ^ 2 := by
    have := sq_abs (a - c)
    have h0 : 0 ≤ |a - c| := abs_nonneg _
    nlinarith
  have hk : (a - c) ^ 2 / (a * (1 - a)) ≤ (16 / 3) * D ^ 2 := by
    rw [div_le_iff₀ hpp]
    have : 3 / 16 ≤ a * (1 - a) := by nlinarith
    nlinarith [sq_nonneg (a - c)]
  have := Real.add_one_le_exp ((16 / 3 : ℝ) * D ^ 2)
  linarith

end LRBForkB

open LRBForkB in
theorem solution {d N : ℕ} (A : SamplingAlgorithm d N)
    (p q : Fin d → ℝ) (hp : p ∈ cube d (1 / 4) (3 / 4))
    (hq : q ∈ cube d 0 1) :
    (∫⁻ z, ((transcriptLaw A q).rnDeriv (transcriptLaw A p) z) ^ 2
      ∂(transcriptLaw A p)) ≤
      ENNReal.ofReal (Real.exp ((16 / 3 : ℝ) * (N : ℝ) * ‖p - q‖ ^ 2)) := by
  set ν : Measure (A.Ω × (Fin N → Bool)) := A.μ.prod Measure.count with hν
  set fp : A.Ω × (Fin N → Bool) → ℝ≥0∞ := fun z => ENNReal.ofReal (pathWeight A p z) with hfp
  set fq : A.Ω × (Fin N → Bool) → ℝ≥0∞ := fun z => ENNReal.ofReal (pathWeight A q z) with hfq
  have hP : transcriptLaw A p = ν.withDensity fp := rfl
  have hQ : transcriptLaw A q = ν.withDensity fq := rfl
  have mfp : Measurable fp := ENNReal.measurable_ofReal.comp (pathWeight_measurable A p)
  have mfq : Measurable fq := ENNReal.measurable_ofReal.comp (pathWeight_measurable A q)
  have wpos : ∀ z, 0 < pathWeight A p z := fun z =>
    Finset.prod_pos (fun t _ => bern_pos _ (hp _) _)
  have wnn : ∀ z, 0 ≤ pathWeight A q z := fun z =>
    Finset.prod_nonneg (fun t _ => bern_nonneg _ (hq _) _)
  have : SigmaFinite (ν.withDensity fq) :=
    SigmaFinite.withDensity_of_ne_top' (fun z => ENNReal.ofReal_ne_top)
  have h1 : (ν.withDensity fq).rnDeriv (ν.withDensity fp) =ᵐ[ν]
      fun z => (fp z)⁻¹ * (ν.withDensity fq).rnDeriv ν z :=
    Measure.rnDeriv_withDensity_right _ ν mfp.aemeasurable
      (ae_of_all _ (fun z => by simp [fp, wpos z]))
      (ae_of_all _ (fun z => ENNReal.ofReal_ne_top))
  have h2 : (ν.withDensity fq).rnDeriv ν =ᵐ[ν] fq := Measure.rnDeriv_withDensity ν mfq
  have h3 : (ν.withDensity fq).rnDeriv (ν.withDensity fp) =ᵐ[ν]
      fun z => (fp z)⁻¹ * fq z := by
    filter_upwards [h1, h2] with z e1 e2
    rw [e1, e2]
  have h4 := (withDensity_absolutelyContinuous ν fp).ae_eq h3
  have h5 : (fun z => (ν.withDensity fq).rnDeriv (ν.withDensity fp) z ^ 2) =ᵐ[ν.withDensity fp]
      fun z => ((fp z)⁻¹ * fq z) ^ 2 := by
    filter_upwards [h4] with z e
    rw [e]
  rw [hP, hQ, lintegral_congr_ae h5]
  rw [lintegral_withDensity_eq_lintegral_mul ν mfp (by fun_prop)]
  set G : A.Ω × (Fin N → Bool) → ℝ := fun z => pathWeight A q z ^ 2 / pathWeight A p z
  have hpt : ∀ z, (fp * fun z => ((fp z)⁻¹ * fq z) ^ 2) z = ENNReal.ofReal (G z) := by
    intro z
    simp only [Pi.mul_apply, fp, fq, G]
    rw [← ENNReal.ofReal_inv_of_pos (wpos z), ← ENNReal.ofReal_mul (inv_pos.2 (wpos z)).le,
      ← ENNReal.ofReal_pow (by have := wpos z; have := wnn z; positivity),
      ← ENNReal.ofReal_mul (wpos z).le]
    congr 1
    have := (wpos z).ne'
    field_simp
  simp_rw [hpt]
  have mG : Measurable G := by
    have := pathWeight_measurable A p
    have := pathWeight_measurable A q
    fun_prop
  rw [hν, lintegral_prod (fun z => ENNReal.ofReal (G z)) (ENNReal.measurable_ofReal.comp mG).aemeasurable]
  set K : ℝ := Real.exp ((16 / 3 : ℝ) * ‖p - q‖ ^ 2)
  have hKN : K ^ N = Real.exp ((16 / 3 : ℝ) * (N : ℝ) * ‖p - q‖ ^ 2) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [← hKN]
  have inner : ∀ ω : A.Ω, ∫⁻ x, ENNReal.ofReal (G (ω, x)) ∂Measure.count ≤ ENNReal.ofReal (K ^ N) := by
    intro ω
    rw [lintegral_fintype]
    simp only [Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => by
      have := wpos (ω, x); have := wnn (ω, x); positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hG : ∀ x : Fin N → Bool, G (ω, x) =
        ∏ t, (fun (t : Fin N) (h : Fin t.val → Bool) (b : Bool) =>
          bernMass (q (A.choose t ω h)) b ^ 2 / bernMass (p (A.choose t ω h)) b) t
          (historyPrefix x t) (x t) := by
      intro x
      simp only [G, pathWeight]
      rw [Finset.prod_div_distrib, Finset.prod_pow]
    simp_rw [hG]
    refine adaptive_sum_le K (Real.exp_pos _).le N (fun (t : Fin N) (h : Fin t.val → Bool) (b : Bool) =>
          bernMass (q (A.choose t ω h)) b ^ 2 / bernMass (p (A.choose t ω h)) b) ?_ ?_
    · intro t h b
      have := bern_pos _ (hp (A.choose t ω h)) b
      have := bern_nonneg _ (hq (A.choose t ω h)) b
      positivity
    · intro t h
      apply step_bound _ _ _ (hp _)
      have := norm_le_pi_norm (p - q) (A.choose t ω h)
      simpa [Real.norm_eq_abs] using this
  calc ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (G (ω, x)) ∂Measure.count ∂A.μ
      ≤ ∫⁻ ω, ENNReal.ofReal (K ^ N) ∂A.μ := lintegral_mono inner
    _ = ENNReal.ofReal (K ^ N) := by simp

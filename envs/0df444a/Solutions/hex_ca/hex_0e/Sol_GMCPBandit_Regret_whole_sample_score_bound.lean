-- Prove2me | solution 1 for GMCPBandit.Regret.whole_sample_score_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:54:17.51449+00:00
-- url     : https://prove2.me/submissions/e97c460c-7bfa-444b-b1b2-c2db360af4e9

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_b6.hex_ba.Thm_GMCPBandit_Regret_whole_sample_azuma
import Theorems.hex_b5.hex_48.Thm_GMCPBandit_Regret_glm_score_subgaussian
import Theorems.hex_ec.hex_06.Thm_GMCPBandit_Regret_measurable_deriv_param

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma wsc_abs_dot_le {d : ℕ} (x v : Fin d → ℝ) (xmax : ℝ) (hx : ∀ j, |x j| ≤ xmax) :
    |x ⬝ᵥ v| ≤ xmax * l1 v := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d K : ℕ} [NeZero K] (𝒳 : Set (Fin d → ℝ))
    (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b σ σ2 σ3 : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (k : Fin K) (i : Fin d) (T : ℕ) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    P {ω | τ ≤ |∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i|} ≤
      ENNReal.ofReal (2 * Real.exp (-τ ^ 2 / (2 * T * (σ * xmax) ^ 2))) := by
  classical
  set I := Set.Icc (-Rmax) Rmax with hI
  have hxmax : 0 < xmax := hA1.1
  have hb : 0 < b := hA1.2.2.2.2.1
  have hσ : 0 < σ := hA5.1
  have hB : 0 < b * xmax := by positivity
  have hF : ∀ r ∈ I, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ :=
    fun r hr => ⟨(hA5.2.2.2 r hr).1, fun η hη => ((hA5.2.2.2 r hr).2.2 η hη).1⟩
  -- a jointly measurable version of the score
  set Φ : ℝ → ℝ → ℝ := fun r η => if r ∈ I then negLogDens g r η else 0 with hΦ
  have hΦm : Measurable (Function.uncurry Φ) := by
    have hm : Measurable (fun p : ℝ × ℝ => negLogDens g p.1 p.2) := by
      unfold negLogDens
      exact (Real.measurable_log.comp hglm.measurable_g).neg
    exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) hm measurable_const
  have hΦd : ∀ r, Differentiable ℝ (Φ r) := by
    intro r
    by_cases hr : r ∈ I
    · simpa [hΦ, hr] using (hF r hr).1.differentiable (by simp)
    · simp [hΦ, hr]
  have hD := measurable_deriv_param Φ hΦm hΦd
  set ψ : (Fin d → ℝ) → ℝ → ℝ := fun x r => deriv (Φ r) (x ⬝ᵥ β k) * x i with hψ
  have hψm : Measurable (Function.uncurry ψ) := by
    have h1 : Measurable (fun p : (Fin d → ℝ) × ℝ => (p.2, p.1 ⬝ᵥ β k)) :=
      measurable_snd.prodMk ((continuous_fst.dotProduct continuous_const).measurable)
    exact (hD.comp h1).mul ((measurable_pi_apply i).comp measurable_fst)
  have hψeq : ∀ x r, r ∈ I → ψ x r = deriv (fun η => negLogDens g r η) (x ⬝ᵥ β k) * x i := by
    intro x r hr
    simp only [hψ, hΦ, hr, if_true]
  have hae : ∀ᵐ r ∂ν, r ∈ I := by rw [ae_iff]; exact hglm.concentrated
  -- conditional mgf bound
  have hmgf : ∀ (c : ℝ), (c = 1 ∨ c = -1) → ∀ x ∈ 𝒳, ∀ l : ℝ,
      ∫⁻ r, ENNReal.ofReal (Real.exp (l * (c * ψ x r))) * ENNReal.ofReal (g r (x ⬝ᵥ β k)) ∂ν ≤
        ENNReal.ofReal (Real.exp ((σ * xmax) ^ 2 * l ^ 2 / 2)) := by
    intro c hc x hx l
    have hxi : ∀ j, |x j| ≤ xmax := hA1.2.2.2.2.2.1 x hx
    have hη : |x ⬝ᵥ β k| ≤ b * xmax := by
      have := wsc_abs_dot_le x (β k) xmax hxi
      have hl := hA1.2.2.2.2.2.2.2.2 k
      nlinarith
    obtain ⟨hint, hbd⟩ := glm_score_subgaussian ν g Rmax hglm (b * xmax) σ hB hF (x ⬝ᵥ β k) hη
      (c * x i) l
    have hcongr : ∀ᵐ r ∂ν, ENNReal.ofReal (Real.exp (l * (c * ψ x r))) *
        ENNReal.ofReal (g r (x ⬝ᵥ β k)) = ENNReal.ofReal (Real.exp (l * (c * x i *
          deriv (fun η => negLogDens g r η) (x ⬝ᵥ β k))) * g r (x ⬝ᵥ β k)) := by
      filter_upwards [hae] with r hr
      rw [hψeq x r hr, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 3; ring
    rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      (hae.mono fun r hr => mul_nonneg (Real.exp_pos _).le (hglm.pos r hr _).le)]
    refine ENNReal.ofReal_le_ofReal (hbd.trans (Real.exp_le_exp.mpr ?_))
    have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
    have : (c * x i * σ) ^ 2 ≤ (σ * xmax) ^ 2 := by
      rw [mul_pow, mul_pow, hc2, one_mul, mul_pow, mul_comm (σ ^ 2)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hxi i)).1 (abs_le.mp (hxi i)).2)
        (sq_nonneg _)
    have hl2 : 0 ≤ l ^ 2 / 2 := by positivity
    nlinarith
  have hM : 0 < σ * xmax := by positivity
  have hpos := whole_sample_azuma 𝒳 PX ν g β Rmax b hglm P X R V A hprim sel hsel tb htb θ k
    (fun x r => 1 * ψ x r) (by have := (measurable_const (a := (1:ℝ))).mul hψm; exact this) (σ * xmax) hM (hmgf 1 (Or.inl rfl)) T τ hτ
  have hneg := whole_sample_azuma 𝒳 PX ν g β Rmax b hglm P X R V A hprim sel hsel tb htb θ k
    (fun x r => -1 * ψ x r) (by have := (measurable_const (a := (-1:ℝ))).mul hψm; exact this) (σ * xmax) hM (hmgf (-1) (Or.inr rfl)) T τ hτ
  -- identify the sums
  have hsum : ∀ ω, ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T, ψ (X s ω) (R s ω k) =
      ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i := by
    intro ω
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs1 : 1 ≤ s := by
      unfold wholeSet at hs; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    exact hψeq _ _ (abs_le.mp (hprim.reward_bounded s hs1 ω k))
  have hsub : {ω | τ ≤ |∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i|} ⊆
      {ω | τ ≤ ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T, 1 * ψ (X s ω) (R s ω k)} ∪
      {ω | τ ≤ ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T, -1 * ψ (X s ω) (R s ω k)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    simp only [one_mul, neg_one_mul, Finset.sum_neg_distrib, hsum]
    rcases le_abs'.mp hω with h | h
    · right; linarith
    · left; exact h
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-τ ^ 2 / (2 * T * (σ * xmax) ^ 2))) +
        ENNReal.ofReal (Real.exp (-τ ^ 2 / (2 * T * (σ * xmax) ^ 2))) := add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * Real.exp (-τ ^ 2 / (2 * T * (σ * xmax) ^ 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf


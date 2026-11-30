-- Prove2me | solution 1 for RobustPower.StochGap.Supplement.theorem_2_2_robust_le_two_div_delta_stoch
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:58.151234+00:00
-- url     : https://prove2.me/submissions/9598400d-1c8d-4e58-8c63-ff84227bc4f6

import Mathlib
import Definitions.hex_89.hex_54.Def_RobustPower_StochGap_SymmetricSets
import Definitions.hex_7c.hex_fe.Def_RobustPower_StochGap_Problems

open MeasureTheory Matrix

open RobustPower
open RobustPower.StochGap

/-- Theorem 2.2 (pp. 14–15), corrected: no integer second-stage variables (`I₂ = ∅`), a
symmetric uncertainty set `range b ⊆ ℝᵐ₊` with point of symmetry `b(ω⁰)`, some `δ > 0` with
`δ • b(ω⁰) ∈ range b` and `E_μ[b] ≥ δ • b(ω⁰)` (2.16). Then `z_Rob(b) ≤ (2/δ) · z_Stoch(b)`,
provided all right-hand sides are zero, the first stage is continuous (`I₁ = ∅`), or the scaling factor `2/δ` is a natural
number (so that scaling preserves the integer first-stage coordinates). -/
theorem solution {m n₁ n₂ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (b : Ω → Fin m → ℝ) (hb : ∀ ω, 0 ≤ b ω) (hbint : Integrable b μ)
    (I₁ : Set (Fin n₁)) (ω₀ : Ω)
    (hsym : RobustPower.StochGap.IsSymmetricAbout (Set.range b) (b ω₀))
    (δ : ℝ) (hδ : 0 < δ) (hδmem : δ • b ω₀ ∈ Set.range b)
    (hmean : δ • b ω₀ ≤ ∫ ω, b ω ∂μ)
    (hscale : (∀ ω, b ω = 0) ∨ I₁ = ∅ ∨ ∃ k : ℕ, 2 / δ = (k : ℝ)) :
    RobustPower.StochGap.zRob A B b I₁ ∅ c d ≤
      ((2 / δ : ℝ) : EReal) * RobustPower.StochGap.zStoch μ A B b I₁ ∅ c d := by
        set r : ℝ := 2 / δ with hr_def
        have hr : 0 < r := by positivity
        -- every point of the range is at most 2 b ω₀
        have hle2 : ∀ ω, b ω ≤ (2:ℝ) • b ω₀ := by
          intro ω
          have h1 : b ω₀ + (b ω - b ω₀) ∈ Set.range b := by simp
          have h2 := (hsym.2 (b ω - b ω₀)).1 h1
          obtain ⟨ω', hω'⟩ := h2
          have h3 := hb ω'
          rw [hω'] at h3
          intro i
          have := h3 i
          simp only [Pi.zero_apply, Pi.sub_apply] at this
          simp only [Pi.smul_apply, smul_eq_mul]
          linarith
        have key : ∀ x y, StochFeasible μ A B b I₁ ∅ x y →
            zRob A B b I₁ ∅ c d ≤ ((r * (c ⬝ᵥ x + ∫ ω, d ⬝ᵥ y ω ∂μ) : ℝ) : EReal) := by
          rintro x y ⟨hx, hyint, hy⟩
          have hyi : ∀ j, Integrable (fun ω => y ω j) μ := hyint.eval
          have hbi : ∀ i, Integrable (fun ω => b ω i) μ := hbint.eval
          have hy0 : ∀ ω j, 0 ≤ y ω j := fun ω j => (hy ω).1.1 j
          have hdy : ∫ ω, d ⬝ᵥ y ω ∂μ = d ⬝ᵥ (∫ ω, y ω ∂μ) := by
            simp only [dotProduct]
            rw [integral_finsetSum _ (fun j _ => (hyi j).const_mul (d j))]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [eval_integral hyi, integral_const_mul]
          have hv0 : 0 ≤ c ⬝ᵥ x + ∫ ω, d ⬝ᵥ y ω ∂μ := by
            have : 0 ≤ c ⬝ᵥ x := dotProduct_nonneg_of_nonneg hc hx.1
            have : 0 ≤ ∫ ω, d ⬝ᵥ y ω ∂μ :=
              integral_nonneg fun ω => dotProduct_nonneg_of_nonneg hd (fun j => hy0 ω j)
            linarith
          -- mean feasibility
          have hmeanfeas : (∫ ω, b ω ∂μ) ≤ A *ᵥ x + B *ᵥ (∫ ω, y ω ∂μ) := by
            intro i
            rw [eval_integral hbi]
            have : (A *ᵥ x + B *ᵥ (∫ ω, y ω ∂μ)) i = ∫ ω, (A *ᵥ x + B *ᵥ y ω) i ∂μ := by
              simp only [Pi.add_apply, mulVec, dotProduct]
              rw [integral_add (integrable_const _)
                (integrable_finsetSum _ (fun j _ => (hyi j).const_mul (B i j)))]
              rw [integral_const, integral_finsetSum _ (fun j _ => (hyi j).const_mul (B i j))]
              rw [probReal_univ, one_smul]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [eval_integral hyi, integral_const_mul]
            rw [this]
            refine integral_mono (hbi i) ?_ (fun ω => (hy ω).2 i)
            simp only [Pi.add_apply, mulVec, dotProduct]
            exact (integrable_const _).add (integrable_finsetSum _ (fun j _ => (hyi j).const_mul (B i j)))
          have hfeasR : ∀ ω, b ω ≤ A *ᵥ (r • x) + B *ᵥ (r • ∫ ω, y ω ∂μ) := by
            intro ω i
            have h1 := hle2 ω i
            have h2 := hmean i
            have h3 := hmeanfeas i
            simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1 h2 h3 ⊢
            rw [mulVec_smul, mulVec_smul]
            simp only [Pi.smul_apply, smul_eq_mul]
            have : b ω₀ i ≤ (A *ᵥ x) i / δ + (B *ᵥ ∫ ω, y ω ∂μ) i / δ := by
              rw [← add_div, le_div_iff₀ hδ]; linarith
            rw [hr_def]
            have e : 2 / δ * (A *ᵥ x) i + 2 / δ * (B *ᵥ ∫ ω, y ω ∂μ) i
                = 2 * ((A *ᵥ x) i / δ + (B *ᵥ ∫ ω, y ω ∂μ) i / δ) := by ring
            rw [e]; linarith
          rcases hscale with h0 | hI | ⟨k, hk⟩
          · -- zero right-hand sides
            have hf : RobFeasible A B b I₁ ∅ 0 0 := by
              refine ⟨⟨le_refl _, fun i _ => ⟨0, by simp⟩⟩, ⟨le_refl _, fun i hi => hi.elim⟩, ?_⟩
              intro ω; rw [h0 ω]; simp
            refine (iInf_le_of_le 0 (iInf_le_of_le 0 (iInf_le_of_le hf ?_)))
            simp only [dotProduct_zero, add_zero]
            exact_mod_cast mul_nonneg hr.le hv0
          all_goals
            have hf : RobFeasible A B b I₁ ∅ (r • x) (r • ∫ ω, y ω ∂μ) := by
              refine ⟨⟨fun i => by simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; exact mul_nonneg hr.le (hx.1 i), ?_⟩,
                ⟨fun j => ?_, fun i hi => hi.elim⟩, hfeasR⟩
              · first
                | (intro i hi; rw [hI] at hi; exact hi.elim)
                | (intro i hi; obtain ⟨z, hz⟩ := hx.2 i hi
                   exact ⟨k * z, by simp only [Pi.smul_apply, smul_eq_mul, hz, hk]; push_cast; ring⟩)
              · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
                exact mul_nonneg hr.le (by rw [eval_integral hyi]; exact integral_nonneg fun ω => hy0 ω j)
            refine (iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le hf ?_)))
            rw [hdy, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_add]
        -- conclude
        have hrE : (0:EReal) < (r:EReal) := by exact_mod_cast hr
        have hrT : (r:EReal) ≠ ⊤ := EReal.coe_ne_top r
        rw [← EReal.div_le_iff_le_mul hrE hrT]
        unfold zStoch
        refine le_iInf fun x => le_iInf fun y => le_iInf fun h => ?_
        rw [EReal.div_le_iff_le_mul hrE hrT]
        have := key x y h
        rw [EReal.coe_mul] at this
        exact this

-- Prove2me | solution 1 for GMCPBandit.Regret.whole_sample_curvature_event_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:34:32.383192+00:00
-- url     : https://prove2.me/submissions/ea7d6479-0030-46e9-a4c5-e0c6b7b0b025

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_ae.hex_73.Thm_GMCPBandit_Regret_whole_sample_hessian_entry
import Theorems.hex_0a.hex_33.Thm_GMCPBandit_Regret_sample_curvature_from_net
import Theorems.hex_d9.hex_92.Thm_GMCPBandit_Regret_l1_ball_net

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret


private lemma wcu_d2_nonneg (g : ℝ → ℝ → ℝ) (Rmax b xmax σ σ2 σ3 : ℝ) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (η : ℝ) :
    0 ≤ iteratedDeriv 2 (fun η => negLogDens g r η) η := by
  have hcd := (hA5.2.2.2 r hr).1
  have hcv := (hA5.2.2.2 r hr).2.1
  have hmono := hcv.monotoneOn_deriv (fun x _ => (hcd.differentiable (by simp)) x)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (monotoneOn_univ.mp hmono).deriv_nonneg

private lemma wcu_d2_lip (g : ℝ → ℝ → ℝ) (Rmax b xmax σ σ2 σ3 : ℝ) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (t₁ t₂ : ℝ) (h₁ : |t₁| ≤ xmax * b)
    (h₂ : |t₂| ≤ xmax * b) :
    |iteratedDeriv 2 (fun η => negLogDens g r η) t₁ -
      iteratedDeriv 2 (fun η => negLogDens g r η) t₂| ≤ σ3 * |t₁ - t₂| := by
  have hcd := (hA5.2.2.2 r hr).1
  have hdiff : Differentiable ℝ (iteratedDeriv 2 (fun η => negLogDens g r η)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (ContDiff.iterate_deriv 2 hcd).differentiable (by simp)
  have hmem : ∀ t, |t| ≤ xmax * b → t ∈ Set.Icc (-(b * xmax)) (b * xmax) := fun t ht => by
    rw [mul_comm] at ht; exact abs_le.mp ht
  have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (-(b * xmax)) (b * xmax))
    (f := iteratedDeriv 2 (fun η => negLogDens g r η)) (C := σ3) (fun x _ => hdiff x)
    (fun x hx => by
      rw [← iteratedDeriv_succ]
      exact ((hA5.2.2.2 r hr).2.2 x (abs_le.mpr hx)).2.2)
    (convex_Icc _ _) (hmem t₂ h₂) (hmem t₁ h₁)
  simpa [Real.norm_eq_abs] using this

private lemma wcu_reindex (f : ℕ → ℝ) (T : ℕ) :
    ∑ j : Fin T, f ((j : ℕ) + 1) = ∑ s ∈ Finset.Icc 1 T, f s := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1)) T]
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private lemma wcu_term_hess {d : ℕ} (U : Set (Fin d → ℝ)) [DecidablePred (· ∈ U)] (x : Fin d → ℝ)
    (F : ℝ → ℝ) (ξ : Fin d → ℝ) (i l : Fin d) :
    (Set.univ : Set (Fin d → ℝ)).indicator (fun _ => (1 : ℝ)) (if x ∈ U then x else 0) *
        F ((if x ∈ U then x else 0) ⬝ᵥ ξ) * (if x ∈ U then x else 0) i *
        (if x ∈ U then x else 0) l =
      U.indicator (fun _ => (1 : ℝ)) x * F (x ⬝ᵥ ξ) * x i * x l := by
  by_cases hx : x ∈ U
  · simp [hx]
  · simp [hx]

private lemma wcu_term_quad {d : ℕ} (U : Set (Fin d → ℝ)) [DecidablePred (· ∈ U)] (x : Fin d → ℝ)
    (F : ℝ → ℝ) (ξ u : Fin d → ℝ) :
    F ((if x ∈ U then x else 0) ⬝ᵥ ξ) * ((if x ∈ U then x else 0) ⬝ᵥ u) ^ 2 =
      U.indicator (fun _ => (1 : ℝ)) x * F (x ⬝ᵥ ξ) * (x ⬝ᵥ u) ^ 2 := by
  by_cases hx : x ∈ U
  · simp [hx]
  · simp [hx]

end GMCPBandit.Regret

open GMCPBandit.Regret

universe u

theorem solution {d K : ℕ} (𝒳 : Set (Fin d → ℝ))
    (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b h σ σ2 σ3 : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (S : Finset (Fin d)) (κ' : ℝ) (δ : ℝ) (hδ : 0 < δ) (hδM : δ ≤ σ2 * xmax ^ 2) :
    ∃ N : ℕ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ k : Fin K, MeasurableSet (optRegion 𝒳 ν g β h k) →
    (∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      κ' * l1 (restrictTo S u) ^ 2 ≤
        (PX (optRegion 𝒳 ν g β h k)).toReal * (u ⬝ᵥ (condHessian 𝒳 PX ν g β h k ξ).mulVec u)) →
    ∀ T : ℕ, 1 ≤ T →
      P.real {ω | ¬ ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
        l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
        (κ' - 17 * δ) * l1 (restrictTo S u) ^ 2 * T ≤
          ∑ s ∈ Finset.Icc 1 T, (optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) *
              (X s ω ⬝ᵥ u) ^ 2} ≤
        N * (2 * Real.exp (-((T : ℝ) * δ ^ 2 / (16 * (σ2 * xmax ^ 2) ^ 2)))) := by
  classical
  obtain ⟨hxmax, -, -, -, hb, hdom, -, -, -⟩ := id hA1
  have hσ3 : 0 < σ3 := hA5.2.2.1
  set η := δ / (16 * σ3 * xmax ^ 3) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨N0, hN0, hnet⟩ := l1_ball_net (d := d) b η hb.le hη
  refine ⟨N0.card * d * d, ?_⟩
  intro Ω _ P _ X R V A hprim k hU hRE T hT
  set U := optRegion 𝒳 ν g β h k with hUdef
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun ξ' =>
    Matrix.of (fun i l => (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ' i l) with hM
  set E : (Fin d → ℝ) → Fin d → Fin d → Set Ω := fun ξ' i l => {ω | δ * T ≤
      |∑ s ∈ Finset.Icc 1 T, (U.indicator (fun _ => (1 : ℝ)) (X s ω) *
          iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l -
        (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ' i l)|} with hE
  set ε := 2 * Real.exp (-((T : ℝ) * δ ^ 2 / (16 * (σ2 * xmax ^ 2) ^ 2))) with hεdef
  have hEP : ∀ ξ' ∈ N0, ∀ i l, P.real (E ξ' i l) ≤ ε := by
    intro ξ' hξ' i l
    have hτm : δ * T ≤ 4 * T * (σ2 * xmax ^ 2) := by nlinarith
    have := whole_sample_hessian_entry P 𝒳 PX ν g β xmax s Rmax βmin b h σ σ2 σ3 X R V A hglm
      hprim hA1 hA5 k hU ξ' (hN0 ξ' hξ') i l T (δ * T) (by positivity) hτm
    refine this.trans (le_of_eq ?_)
    rw [hεdef]
    congr 3
    field_simp
  -- union bound
  have hB : P.real (⋃ ξ' ∈ N0, ⋃ i : Fin d, ⋃ l : Fin d, E ξ' i l) ≤ N0.card * d * d * ε := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hstep : ∀ ξ' ∈ N0, P.real (⋃ i : Fin d, ⋃ l : Fin d, E ξ' i l) ≤ (d : ℝ) * ((d : ℝ) * ε) := by
      intro ξ' hξ'
      have hi : ∀ i, P.real (⋃ l, E ξ' i l) ≤ (d : ℝ) * ε := by
        intro i
        refine (measureReal_iUnion_fintype_le _).trans ?_
        refine (Finset.sum_le_sum fun l _ => hEP ξ' hξ' i l).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply le_of_eq; ring
  -- inclusion
  have hcardT : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  have hsub : {ω | ¬ ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
        l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
        (κ' - 17 * δ) * l1 (restrictTo S u) ^ 2 * T ≤
          ∑ s ∈ Finset.Icc 1 T, U.indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) *
              (X s ω ⬝ᵥ u) ^ 2} ⊆ ⋃ ξ' ∈ N0, ⋃ i : Fin d, ⋃ l : Fin d, E ξ' i l := by
    intro ω hω
    by_contra hn
    apply hω
    simp only [Set.mem_iUnion, not_exists] at hn
    set D : Fin T → (Fin d → ℝ) × ℝ := fun j =>
      (if X ((j : ℕ) + 1) ω ∈ U then X ((j : ℕ) + 1) ω else 0, R ((j : ℕ) + 1) ω k) with hD
    set F2 : ℝ → ℝ → ℝ := fun r t => iteratedDeriv 2 (fun η => negLogDens g r η) t with hF2def
    have hr : ∀ j : Fin T, (D j).2 ∈ Set.Icc (-Rmax) Rmax := fun j =>
      abs_le.mp (hprim.reward_bounded ((j : ℕ) + 1) (by omega) ω k)
    have hx : ∀ (j : Fin T) (i : Fin d), |(D j).1 i| ≤ xmax := by
      intro j i
      simp only [hD]
      split_ifs with hXU
      · exact hdom _ (hprim.mem_domain _ (by omega) ω) i
      · simp [hxmax.le]
    have hdev : ∀ ξ' ∈ N0, ∀ i l, |(∑ j, (Set.univ : Set (Fin d → ℝ)).indicator
        (fun _ => (1 : ℝ)) (D j).1 * F2 (D j).2 ((D j).1 ⬝ᵥ ξ') * (D j).1 i * (D j).1 l) / T -
        M ξ' i l| ≤ δ := by
      intro ξ' hξ' i l
      have h1 := hn ξ' hξ' i l
      simp only [hE, Set.mem_setOf_eq, not_le] at h1
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardT] at h1
      have hsum : (∑ j, (Set.univ : Set (Fin d → ℝ)).indicator
          (fun _ => (1 : ℝ)) (D j).1 * F2 (D j).2 ((D j).1 ⬝ᵥ ξ') * (D j).1 i * (D j).1 l) =
          ∑ s ∈ Finset.Icc 1 T, U.indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l := by
        rw [← wcu_reindex]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact wcu_term_hess U (X ((j : ℕ) + 1) ω)
          (fun t => iteratedDeriv 2 (fun η => negLogDens g (R ((j : ℕ) + 1) ω k) η) t) ξ' i l
      rw [hsum]
      have hMe : M ξ' i l = (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ' i l := by
        simp [hM]
      rw [hMe]
      set a := ∑ s ∈ Finset.Icc 1 T, U.indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ') * X s ω i * X s ω l
      set c := (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ' i l
      have e : a / T - c = (a - T * c) / T := by field_simp
      rw [e, abs_div, abs_of_pos hTr, div_le_iff₀ hTr]
      linarith
    have hRE' : ∀ ξ' ∈ N0, ∀ u : Fin d → ℝ, l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
        κ' * l1 (restrictTo S u) ^ 2 ≤ u ⬝ᵥ (M ξ').mulVec u := by
      intro ξ' hξ' u hu
      have hMeq : M ξ' = (PX U).toReal • condHessian 𝒳 PX ν g β h k ξ' := by
        ext i l; simp [hM]
      rw [hMeq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact hRE ξ' (hN0 ξ' hξ') u hu
    have hcurv := sample_curvature_from_net hT D Set.univ F2 S N0 M xmax b σ3 η δ κ'
      hxmax.le hσ3.le hη.le hδ.le hx
      (fun j t => wcu_d2_nonneg g Rmax b xmax σ σ2 σ3 hA5 _ (hr j) t)
      (fun j t₁ t₂ h₁ h₂ => wcu_d2_lip g Rmax b xmax σ σ2 σ3 hA5 _ (hr j) t₁ t₂ h₁ h₂)
      hN0 hnet hdev hRE'
    intro ξ hξ u hu
    have h2 := hcurv ξ hξ u hu
    have hconst : κ' - 16 * δ - 16 * σ3 * η * xmax ^ 3 = κ' - 17 * δ := by
      rw [hηdef]; field_simp; ring
    rw [hconst] at h2
    have hsum2 : (∑ j, F2 (D j).2 ((D j).1 ⬝ᵥ ξ) * ((D j).1 ⬝ᵥ u) ^ 2) =
        ∑ s ∈ Finset.Icc 1 T, U.indicator (fun _ => (1 : ℝ)) (X s ω) *
          iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) * (X s ω ⬝ᵥ u) ^ 2 := by
      rw [← wcu_reindex]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact wcu_term_quad U (X ((j : ℕ) + 1) ω)
        (fun t => iteratedDeriv 2 (fun η => negLogDens g (R ((j : ℕ) + 1) ω k) η) t) ξ u
    rw [hsum2, le_div_iff₀ hTr] at h2
    exact h2
  calc _ ≤ P.real (⋃ ξ' ∈ N0, ⋃ i : Fin d, ⋃ l : Fin d, E ξ' i l) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ N0.card * d * d * ε := hB
    _ = ((N0.card * d * d : ℕ) : ℝ) * ε := by push_cast; ring


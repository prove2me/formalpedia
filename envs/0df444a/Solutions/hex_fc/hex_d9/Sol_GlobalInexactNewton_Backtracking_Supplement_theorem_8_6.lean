-- Prove2me | solution 1 for GlobalInexactNewton.Backtracking.Supplement.theorem_8_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:10.965826+00:00
-- url     : https://prove2.me/submissions/0e384048-6de1-4786-a282-2a8e9ea59b7b

import Mathlib
import Definitions.hex_26.hex_f1.Def_GlobalInexactNewton_Backtracking_Method
import Definitions.hex_99.hex_4c.Def_GlobalInexactNewton_Backtracking_Supplement_EqualityCurves
import Definitions.hex_1a.hex_2d.Def_GlobalInexactNewton_Backtracking_Supplement_LevenbergMarquardt

open GlobalInexactNewton
open GlobalInexactNewton.Backtracking
open GlobalInexactNewton.Backtracking.Supplement

open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (F : E → E) (hF : ContDiff ℝ 1 F)
    (ηmax t u θmin θmax : ℝ) (x : ℕ → E) (ηbar : ℕ → ℝ)
    (σ : ℕ → ℝ → E) (θ : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (hrun : IsECMRRun F ηmax t θmin θmax x ηbar σ θ m ∨
      IsECTLRun F t u θmin θmax x ηbar σ θ m)
    (hcurve : ∀ k, IsLMCurve F (x k) (ηbar k) (σ k))
    (xstar : E) (hcluster : MapClusterPt xstar atTop x)
    (hinv : (fderiv ℝ F xstar).IsInvertible) :
    F xstar = 0 ∧ Tendsto x atTop (𝓝 xstar) ∧
      ∀ᶠ k in atTop, trialLevel (ηbar k) (θ k) (m k) = ηbar k := by
        classical
        have ht : 0 < t ∧ t < 1 := by
          rcases hrun with ⟨h, _⟩ | ⟨h, _⟩
          · exact h.t_mem
          · exact ⟨h.tu_bounds.1, h.tu_bounds.2.1.trans_lt h.tu_bounds.2.2⟩
        have hθb : 0 < θmin ∧ θmin < θmax ∧ θmax < 1 := by
          rcases hrun with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.θ_bounds
        have hθm : ∀ k, ∀ j < m k, θ k j ∈ Set.Icc θmin θmax := by
          rcases hrun with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.θ_mem
        have hrej : ∀ k, ∀ j < m k, ¬ SuffDecrease F t (x k) (σ k (trialLevel (ηbar k) (θ k) j))
            (trialLevel (ηbar k) (θ k) j) := by
          rcases hrun with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.rejected
        have hacc : ∀ k, SuffDecrease F t (x k) (σ k (trialLevel (ηbar k) (θ k) (m k)))
            (trialLevel (ηbar k) (θ k) (m k)) := by
          rcases hrun with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.accepted
        have hstep : ∀ k, x (k + 1) = x k + σ k (trialLevel (ηbar k) (θ k) (m k)) := by
          rcases hrun with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.step
        have hEC : ∀ k, IsEqualityCurve F (x k) (ηbar k) (σ k) := by
          rcases hrun with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        have hlev : ∀ k, ηbar k < 1 → ∀ j ≤ m k,
            ηbar k ≤ trialLevel (ηbar k) (θ k) j ∧ trialLevel (ηbar k) (θ k) j < 1 := by
          intro k hk j
          induction j with
          | zero => intro _; exact ⟨le_rfl, hk⟩
          | succ j ih =>
            intro hj
            obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hj)
            have hθj := hθm k j hj
            have h1 : 0 < θ k j := lt_of_lt_of_le hθb.1 hθj.1
            have h2 : θ k j < 1 := lt_of_le_of_lt hθj.2 hθb.2.2
            show ηbar k ≤ 1 - θ k j * (1 - trialLevel (ηbar k) (θ k) j) ∧
              1 - θ k j * (1 - trialLevel (ηbar k) (θ k) j) < 1
            have ha : 0 < 1 - trialLevel (ηbar k) (θ k) j := sub_pos.mpr ih2
            have hb : θ k j * (1 - trialLevel (ηbar k) (θ k) j) ≤ 1 - trialLevel (ηbar k) (θ k) j :=
              mul_le_of_le_one_left ha.le h2.le
            have hc : 0 < θ k j * (1 - trialLevel (ηbar k) (θ k) j) := mul_pos h1 ha
            exact ⟨by linarith, by linarith⟩
        have hηbar : ∀ k, 0 ≤ ηbar k ∧ ηbar k < 1 := by
          rcases hrun with ⟨h, _⟩ | ⟨h, _⟩
          · intro k; exact ⟨(h.ηbar_mem k).1, (h.ηbar_mem k).2.trans_lt h.ηmax_mem.2⟩
          · intro k
            induction k with
            | zero => exact h.ηbar_zero_mem
            | succ k ih =>
              have hl := hlev k ih.2 (m k) le_rfl
              by_cases hc : ‖F (x (k + 1))‖ ≤ (1 - u * (1 - trialLevel (ηbar k) (θ k) (m k))) * ‖F (x k)‖
              · have := h.update_trusted k hc
                exact ⟨this.1, this.2.trans_lt hl.2⟩
              · have := h.update_untrusted k hc
                refine ⟨this.1, this.2.trans_lt ?_⟩
                have := mul_pos hθb.1 (sub_pos.mpr hl.2); linarith
        have hlev' : ∀ k, ∀ j ≤ m k,
            ηbar k ≤ trialLevel (ηbar k) (θ k) j ∧ trialLevel (ηbar k) (θ k) j < 1 :=
          fun k => hlev k (hηbar k).2
        obtain ⟨e, he⟩ := hinv
        obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ‖(e.symm : E →L[ℝ] E)‖ + 1 := ⟨_, rfl⟩
        have hKpos : 0 < K := by rw [hK]; positivity
        have hcontJ : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
        have hdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
        obtain ⟨δ₀, hδ₀, hδ₀J⟩ : ∃ δ₀ > 0, ∀ y, dist y xstar < δ₀ →
            dist (fderiv ℝ F y) (fderiv ℝ F xstar) < 1 / (2 * K) :=
          Metric.continuous_iff.mp hcontJ xstar _ (by positivity)
        have hinj : ∀ y, dist y xstar < δ₀ → ∀ v, ‖v‖ ≤ 2 * K * ‖fderiv ℝ F y v‖ := by
          intro y hy v
          have hd := hδ₀J y hy
          rw [dist_eq_norm] at hd
          have h1 : ‖v‖ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖fderiv ℝ F xstar v‖ := by
            have := (e.symm : E →L[ℝ] E).le_opNorm (fderiv ℝ F xstar v)
            rw [← he] at this ⊢
            simpa using this
          have h2 : ‖(fderiv ℝ F y - fderiv ℝ F xstar) v‖ ≤ ‖fderiv ℝ F y - fderiv ℝ F xstar‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
          rw [ContinuousLinearMap.sub_apply] at h2
          have h3 : ‖fderiv ℝ F xstar v‖ ≤ ‖fderiv ℝ F y v‖ + ‖fderiv ℝ F y v - fderiv ℝ F xstar v‖ := by
            have := norm_sub_le (fderiv ℝ F y v) (fderiv ℝ F y v - fderiv ℝ F xstar v)
            simpa using this
          have h4 : ‖fderiv ℝ F y - fderiv ℝ F xstar‖ * K < 1/2 := by
            have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * K)).mp hd
            linarith
          have h5 : ‖(e.symm : E →L[ℝ] E)‖ ≤ K := by rw [hK]; linarith
          have h6 : 0 ≤ ‖(e.symm : E →L[ℝ] E)‖ := norm_nonneg _
          have h7 : ‖v‖ ≤ K * ‖fderiv ℝ F y v‖ + (‖fderiv ℝ F y - fderiv ℝ F xstar‖ * K) * ‖v‖ := by
            calc ‖v‖ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖fderiv ℝ F xstar v‖ := h1
              _ ≤ K * ‖fderiv ℝ F xstar v‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
              _ ≤ K * (‖fderiv ℝ F y v‖ + ‖fderiv ℝ F y - fderiv ℝ F xstar‖ * ‖v‖) :=
                  mul_le_mul_of_nonneg_left (by linarith) hKpos.le
              _ = _ := by ring
          linarith [mul_le_mul_of_nonneg_right h4.le (norm_nonneg v)]
        have hsurj : ∀ y, dist y xstar < δ₀ → ∀ w, ∃ v, fderiv ℝ F y v = w ∧ ‖v‖ ≤ 2 * K * ‖w‖ := by
          intro y hy w
          have hi : Function.Injective ((fderiv ℝ F y : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
            intro a b hab
            have := hinj y hy (a - b)
            simp only [ContinuousLinearMap.coe_coe] at hab
            rw [map_sub, hab, sub_self, norm_zero, mul_zero] at this
            exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
          obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hi w
          simp only [ContinuousLinearMap.coe_coe] at hv
          refine ⟨v, hv, ?_⟩
          have := hinj y hy v
          rwa [hv] at this
        have key : ∀ S B D μ M : ℝ, 0 ≤ S → 0 ≤ B → 0 < μ → 0 < M → 0 ≤ D →
            B ^ 2 ≤ D + μ * M * S * B → S ^ 2 ≤ M ^ 2 * D → μ * S ^ 2 ≤ D → S * B ≤ 2 * M * D := by
          intro S B D μ M hS hB hμ hM hD h1 h2 h3
          by_cases h : B ^ 2 ≤ 2 * μ * M * S * B
          · rcases eq_or_lt_of_le hB with h0 | hpos
            · rw [← h0]; simp; positivity
            · have hb : B ≤ 2 * μ * M * S := le_of_mul_le_mul_right (by linarith : B * B ≤ 2 * μ * M * S * B) hpos
              calc S * B ≤ S * (2 * μ * M * S) := mul_le_mul_of_nonneg_left hb hS
                _ = 2 * M * (μ * S ^ 2) := by ring
                _ ≤ 2 * M * D := by gcongr
          · push_neg at h
            have hB2 : B ^ 2 < 2 * D := by linarith
            have hsq : (S * B) ^ 2 ≤ (2 * M * D) ^ 2 := by
              have e1 := mul_le_mul_of_nonneg_right h2 (sq_nonneg B)
              have e2 := mul_le_mul_of_nonneg_left hB2.le (by positivity : (0:ℝ) ≤ M ^ 2 * D)
              linarith [sq_nonneg (M * D)]
            by_contra hc
            push_neg at hc
            have : 0 ≤ 2 * M * D := by positivity
            exact absurd hsq (not_le.mpr (pow_lt_pow_left₀ hc this (by norm_num)))
        have hKI : ∀ y, dist y xstar < δ₀ →
            ∀ s ∈ closure {v | IsRegularizedPoint (fderiv ℝ F y) (F y) v},
            ‖s‖ * ‖F y‖ ≤ 4 * K * (‖F y‖ ^ 2 - ‖F y + fderiv ℝ F y s‖ ^ 2) := by
          intro y hy
          have hcl : IsClosed {s : E | ‖s‖ * ‖F y‖ ≤ 4 * K * (‖F y‖ ^ 2 - ‖F y + fderiv ℝ F y s‖ ^ 2)} :=
            isClosed_le (by fun_prop) (by fun_prop)
          intro s0 hs0
          refine closure_minimal ?_ hcl hs0
          rintro s ⟨μn, hμn, heqn⟩
          obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = (μn : ℝ) := ⟨_, rfl⟩
          have hμ : 0 < μ := by rw [hμdef]; exact_mod_cast hμn
          have heq : (fderiv ℝ F y).adjoint (fderiv ℝ F y s) + μ • s = - (fderiv ℝ F y).adjoint (F y) := by
            rw [hμdef, Nat.cast_smul_eq_nsmul]; exact heqn
          obtain ⟨v, hv, hvn⟩ := hsurj y hy (F y)
          have hs := hinj y hy s
          have E1 : inner ℝ ((fderiv ℝ F y).adjoint (fderiv ℝ F y s) + μ • s) s =
              inner ℝ (- (fderiv ℝ F y).adjoint (F y)) s := by rw [heq]
          have E2 : inner ℝ ((fderiv ℝ F y).adjoint (fderiv ℝ F y s) + μ • s) v =
              inner ℝ (- (fderiv ℝ F y).adjoint (F y)) v := by rw [heq]
          simp only [inner_add_left, inner_smul_left, inner_neg_left, conj_trivial,
            ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq] at E1 E2
          rw [hv, real_inner_self_eq_norm_sq] at E2
          have hcomm := real_inner_comm (F y) (fderiv ℝ F y s)
          have hn := norm_add_sq_real (F y) (fderiv ℝ F y s)
          have hsv := abs_real_inner_le_norm s v
          have hsv' : -(inner ℝ s v) ≤ ‖s‖ * ‖v‖ := by
            have := neg_abs_le (inner ℝ s v); linarith [le_abs_self (-(inner ℝ s v)), abs_neg (inner ℝ s v)]
          obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ‖fderiv ℝ F y s‖ ^ 2 + μ * ‖s‖ ^ 2 := ⟨_, rfl⟩
          have hD0 : 0 ≤ D := by rw [hD]; positivity
          have k1 : ‖F y‖ ^ 2 ≤ D + μ * (2 * K) * ‖s‖ * ‖F y‖ := by
            have : μ * (-(inner ℝ s v)) ≤ μ * (‖s‖ * (2 * K * ‖F y‖)) := by
              apply mul_le_mul_of_nonneg_left _ hμ.le
              exact hsv'.trans (mul_le_mul_of_nonneg_left hvn (norm_nonneg _))
            rw [hD]; linarith
          have k2 : ‖s‖ ^ 2 ≤ (2 * K) ^ 2 * D := by
            have : ‖s‖ ^ 2 ≤ (2 * K * ‖fderiv ℝ F y s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
            have : 0 ≤ μ * ‖s‖ ^ 2 := by positivity
            rw [hD]; linarith [mul_nonneg (sq_nonneg (2 * K)) this]
          have k3 : μ * ‖s‖ ^ 2 ≤ D := by rw [hD]; linarith [sq_nonneg ‖fderiv ℝ F y s‖]
          have := key ‖s‖ ‖F y‖ D μ (2 * K) (norm_nonneg _) (norm_nonneg _) hμ (by positivity) hD0 k1 k2 k3
          have hdf : D ≤ ‖F y‖ ^ 2 - ‖F y + fderiv ℝ F y s‖ ^ 2 := by
            rw [hn, hD]
            have : 0 ≤ μ * ‖s‖ ^ 2 := by positivity
            linarith
          show ‖s‖ * ‖F y‖ ≤ 4 * K * (‖F y‖ ^ 2 - ‖F y + fderiv ℝ F y s‖ ^ 2)
          have := mul_le_mul_of_nonneg_left hdf (by positivity : (0:ℝ) ≤ 4 * K)
          linarith
        have hsb : ∀ k, dist (x k) xstar < δ₀ → ∀ η ∈ Set.Icc (ηbar k) 1,
            ‖σ k η‖ ≤ 8 * K * (1 - η) * ‖F (x k)‖ := by
          intro k hk η hη
          by_cases hF0 : F (x k) = 0
          · rw [(hcurve k).1 hF0 η hη, hF0]; simp
          · have hLM := (hcurve k).2 hF0 η hη
            have h1 := hKI (x k) hk (σ k η) hLM
            rw [(hEC k).2.2 η hη] at h1
            have hfpos : 0 < ‖F (x k)‖ := norm_pos_iff.mpr hF0
            have h2 : ‖σ k η‖ * ‖F (x k)‖ ≤ (8 * K * (1 - η) * ‖F (x k)‖) * ‖F (x k)‖ := by
              linarith [mul_nonneg (mul_nonneg hKpos.le (sq_nonneg ‖F (x k)‖)) (sq_nonneg (1 - η))]
            exact le_of_mul_le_mul_right h2 hfpos
        have hH : ∀ c < 1, ∃ δ₁ > 0, δ₁ ≤ δ₀ ∧ ∀ k, dist (x k) xstar < δ₁ → ∀ η ∈ Set.Icc (ηbar k) 1,
            ‖σ k η‖ ≤ δ₁ → ‖F (x k + σ k η)‖ ≤ (1 - c * (1 - η)) * ‖F (x k)‖ := by
          intro c hc
          have hε : 0 < (1 - c) / (8 * K) := by apply div_pos <;> linarith
          obtain ⟨δ', hδ', hδ'J⟩ := Metric.continuous_iff.mp hcontJ xstar _ (half_pos hε)
          refine ⟨min δ₀ (δ' / 2), lt_min hδ₀ (half_pos hδ'), min_le_left _ _, ?_⟩
          intro k hk η hη hσ
          have hk0 : dist (x k) xstar < δ₀ := lt_of_lt_of_le hk (min_le_left _ _)
          have hk' : dist (x k) xstar < δ' / 2 := lt_of_lt_of_le hk (min_le_right _ _)
          have hσ' : ‖σ k η‖ ≤ δ' / 2 := le_trans hσ (min_le_right _ _)
          have hbound : ∀ z ∈ Metric.ball xstar δ',
              ‖fderiv ℝ F z - fderiv ℝ F (x k)‖ ≤ (1 - c) / (8 * K) := by
            intro z hz
            have h1 := hδ'J z hz
            have h2 := hδ'J (x k) (by linarith)
            rw [dist_eq_norm] at h1 h2
            calc ‖fderiv ℝ F z - fderiv ℝ F (x k)‖
                = ‖(fderiv ℝ F z - fderiv ℝ F xstar) - (fderiv ℝ F (x k) - fderiv ℝ F xstar)‖ := by
                  congr 1; abel
              _ ≤ ‖fderiv ℝ F z - fderiv ℝ F xstar‖ + ‖fderiv ℝ F (x k) - fderiv ℝ F xstar‖ :=
                  norm_sub_le _ _
              _ ≤ _ := by linarith
          have hmem2 : x k + σ k η ∈ Metric.ball xstar δ' := by
            rw [Metric.mem_ball, dist_eq_norm]
            calc ‖x k + σ k η - xstar‖ = ‖(x k - xstar) + σ k η‖ := by congr 1; abel
              _ ≤ ‖x k - xstar‖ + ‖σ k η‖ := norm_add_le _ _
              _ < δ' := by rw [← dist_eq_norm]; linarith
          have hmv := (convex_ball xstar δ').norm_image_sub_le_of_norm_fderiv_le'
            (fun z _ => hdiff z) hbound
            (Metric.mem_ball.mpr (by linarith) : x k ∈ Metric.ball xstar δ') hmem2
          rw [add_sub_cancel_left] at hmv
          have hs := hsb k hk0 η hη
          have heqn := (hEC k).2.2 η hη
          have htri : ‖F (x k + σ k η)‖ ≤ ‖F (x k) + fderiv ℝ F (x k) (σ k η)‖ +
              ‖F (x k + σ k η) - F (x k) - fderiv ℝ F (x k) (σ k η)‖ := by
            calc ‖F (x k + σ k η)‖ = ‖(F (x k) + fderiv ℝ F (x k) (σ k η)) +
                  (F (x k + σ k η) - F (x k) - fderiv ℝ F (x k) (σ k η))‖ := by congr 1; abel
              _ ≤ _ := norm_add_le _ _
          rw [heqn] at htri
          have h7 : (1 - c) / (8 * K) * ‖σ k η‖ ≤ (1 - c) / (8 * K) * (8 * K * (1 - η) * ‖F (x k)‖) :=
            mul_le_mul_of_nonneg_left hs hε.le
          have h8 : (1 - c) / (8 * K) * (8 * K * (1 - η) * ‖F (x k)‖) = (1 - c) * (1 - η) * ‖F (x k)‖ := by
            field_simp
          have h9 : (1 - c * (1 - η)) * ‖F (x k)‖ = η * ‖F (x k)‖ + (1 - c) * (1 - η) * ‖F (x k)‖ := by ring
          rw [h9]
          linarith
        have hdec : ∀ k, ‖F (x (k+1))‖ ≤ (1 - t * (1 - trialLevel (ηbar k) (θ k) (m k))) * ‖F (x k)‖ := by
          intro k; have := hacc k; unfold SuffDecrease at this; rw [hstep k]; exact this
        have hdec2 : ∀ k, t * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ ≤
            ‖F (x k)‖ - ‖F (x (k+1))‖ := by
          intro k; have := hdec k; linarith
        have hanti : Antitone (fun k => ‖F (x k)‖) := by
          refine antitone_nat_of_succ_le (fun k => ?_)
          show ‖F (x (k+1))‖ ≤ ‖F (x k)‖
          have h1 := hdec2 k
          have h2 := (hlev' k (m k) le_rfl).2
          have h3 : 0 ≤ 1 - trialLevel (ηbar k) (θ k) (m k) := sub_nonneg.mpr h2.le
          have : 0 ≤ t * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ :=
            mul_nonneg (mul_nonneg ht.1.le h3) (norm_nonneg _)
          linarith
        obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = ⨅ k, ‖F (x k)‖ := ⟨_, rfl⟩
        have hbdd : BddBelow (Set.range fun k => ‖F (x k)‖) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨k, hk⟩
          rw [← hk]
          exact norm_nonneg _
        have hfl : Tendsto (fun k => ‖F (x k)‖) atTop (𝓝 ℓ) := by
          rw [hℓ]; exact tendsto_atTop_ciInf hanti hbdd
        have hℓle : ∀ k, ℓ ≤ ‖F (x k)‖ := by
          intro k
          have h := ciInf_le hbdd k
          rw [hℓ]
          exact h
        have hf0 : ∀ k, ‖F (x k)‖ ≤ ‖F (x 0)‖ := by
          intro k
          exact hanti (Nat.zero_le k)
        have hconv : Tendsto x atTop (𝓝 xstar) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min ε δ₀ := ⟨_, rfl⟩
          have hδpos : 0 < δ := by rw [hδdef]; exact lt_min hε hδ₀
          have hδε : δ ≤ ε := by rw [hδdef]; exact min_le_left _ _
          have hδδ : δ ≤ δ₀ := by rw [hδdef]; exact min_le_right _ _
          have hfreq : ∃ᶠ k in atTop, x k ∈ Metric.ball xstar (δ / 2) :=
            mapClusterPt_iff_frequently.mp hcluster _ (Metric.ball_mem_nhds _ (half_pos hδpos))
          have hev : ∀ᶠ k in atTop, 8 * K * (‖F (x k)‖ - ℓ) < t * (δ / 2) := by
            have : Tendsto (fun k => 8 * K * (‖F (x k)‖ - ℓ)) atTop (𝓝 (8 * K * (ℓ - ℓ))) :=
              (hfl.sub_const ℓ).const_mul _
            rw [sub_self, mul_zero] at this
            exact this.eventually (gt_mem_nhds (mul_pos ht.1 (half_pos hδpos)))
          obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
          have hk1' : dist (x k) xstar < δ / 2 := hk1
          have hdtri : ∀ n, dist (x n) xstar ≤ ‖x n - x k‖ + dist (x k) xstar := by
            intro n
            rw [dist_eq_norm, dist_eq_norm]
            calc ‖x n - xstar‖ = ‖(x n - x k) + (x k - xstar)‖ := by congr 1; abel
              _ ≤ _ := norm_add_le _ _
          have hind : ∀ n, k ≤ n → t * ‖x n - x k‖ ≤ 8 * K * (‖F (x k)‖ - ‖F (x n)‖) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ n hkn ih =>
              have hdn : dist (x n) xstar < δ₀ := by
                have h1 := hdtri n
                have h3 := hℓle n
                have h5 : t * ‖x n - x k‖ < t * (δ / 2) := by linarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 8 * K)]
                have h6 : ‖x n - x k‖ < δ / 2 := lt_of_mul_lt_mul_left h5 ht.1.le
                linarith
              have hs := hsb n hdn _ ⟨(hlev' n (m n) le_rfl).1, (hlev' n (m n) le_rfl).2.le⟩
              have hd := hdec2 n
              have hxs : x (n+1) - x n = σ n (trialLevel (ηbar n) (θ n) (m n)) := by
                rw [hstep n]; abel
              have htri : ‖x (n+1) - x k‖ ≤ ‖x (n+1) - x n‖ + ‖x n - x k‖ := by
                calc ‖x (n+1) - x k‖ = ‖(x (n+1) - x n) + (x n - x k)‖ := by congr 1; abel
                  _ ≤ _ := norm_add_le _ _
              rw [hxs] at htri
              have h9 : t * ‖σ n (trialLevel (ηbar n) (θ n) (m n))‖ ≤
                  8 * K * (‖F (x n)‖ - ‖F (x (n+1))‖) := by
                calc _ ≤ t * (8 * K * (1 - trialLevel (ηbar n) (θ n) (m n)) * ‖F (x n)‖) :=
                      mul_le_mul_of_nonneg_left hs ht.1.le
                  _ = 8 * K * (t * (1 - trialLevel (ηbar n) (θ n) (m n)) * ‖F (x n)‖) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
              linarith [mul_le_mul_of_nonneg_left htri ht.1.le]
          refine ⟨k, fun n hn => ?_⟩
          have h1 := hind n hn
          have h2 := hdtri n
          have h3 := hℓle n
          have h5 : t * ‖x n - x k‖ < t * (δ / 2) := by linarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 8 * K)]
          have h6 : ‖x n - x k‖ < δ / 2 := lt_of_mul_lt_mul_left h5 ht.1.le
          linarith
        have hFl : ‖F xstar‖ = ℓ := by
          have : Tendsto (fun k => ‖F (x k)‖) atTop (𝓝 ‖F xstar‖) :=
            ((hF.continuous.tendsto xstar).comp hconv).norm
          exact tendsto_nhds_unique this hfl
        obtain ⟨δt, hδt, hδt0, hHt⟩ := hH t ht.2
        have hnobt : ∀ k, dist (x k) xstar < δt → ∀ j < m k,
            δt < 8 * K * (1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖ := by
          intro k hk j hj
          by_contra hcon
          push_neg at hcon
          have hl := hlev' k j hj.le
          have hmem : trialLevel (ηbar k) (θ k) j ∈ Set.Icc (ηbar k) 1 := ⟨hl.1, hl.2.le⟩
          have hs := hsb k (lt_of_lt_of_le hk hδt0) _ hmem
          exact hrej k j hj (hHt k hk _ hmem (le_trans hs hcon))
        have hFz : F xstar = 0 := by
          by_contra hne
          have hℓpos : 0 < ℓ := by rw [← hFl]; exact norm_pos_iff.mpr hne
          have h1η : Tendsto (fun k => 1 - trialLevel (ηbar k) (θ k) (m k)) atTop (𝓝 0) := by
            have hup : Tendsto (fun k => (‖F (x k)‖ - ‖F (x (k+1))‖) / (t * ℓ)) atTop (𝓝 0) := by
              have := (hfl.sub (hfl.comp (tendsto_add_atTop_nat 1))).div_const (t * ℓ)
              simpa using this
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
            · intro k
              have := (hlev' k (m k) le_rfl).2
              show (0:ℝ) ≤ 1 - trialLevel (ηbar k) (θ k) (m k)
              linarith
            · intro k
              show 1 - trialLevel (ηbar k) (θ k) (m k) ≤ (‖F (x k)‖ - ‖F (x (k+1))‖) / (t * ℓ)
              rw [le_div_iff₀ (mul_pos ht.1 hℓpos)]
              have h1 := hdec2 k
              have h2 := hℓle k
              have h3 : 0 ≤ 1 - trialLevel (ηbar k) (θ k) (m k) := by
                linarith [(hlev' k (m k) le_rfl).2]
              linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg ht.1.le h3)]
          have hm0 : ∀ᶠ k in atTop, m k = 0 := by
            have hρ : 0 < θmin * δt / (8 * K * ‖F (x 0)‖ + 1) :=
              div_pos (mul_pos hθb.1 hδt) (by positivity)
            filter_upwards [h1η.eventually (gt_mem_nhds hρ),
              hconv.eventually (Metric.ball_mem_nhds xstar hδt)] with k hk1 hk2
            by_contra hmk
            obtain ⟨j, hj⟩ : ∃ j, m k = j + 1 := Nat.exists_eq_succ_of_ne_zero hmk
            have hb := hnobt k hk2 j (by omega)
            have hθj := hθm k j (by omega)
            have hrel : 1 - trialLevel (ηbar k) (θ k) (m k) =
                θ k j * (1 - trialLevel (ηbar k) (θ k) j) := by
              rw [hj]
              show 1 - (1 - θ k j * (1 - trialLevel (ηbar k) (θ k) j)) = _
              ring
            have hlj := (hlev' k j (by omega)).2
            have hf := hf0 k
            have ha : 0 < 1 - trialLevel (ηbar k) (θ k) j := by linarith
            have h1 : θmin * (1 - trialLevel (ηbar k) (θ k) j) ≤ 1 - trialLevel (ηbar k) (θ k) (m k) := by
              rw [hrel]; exact mul_le_mul_of_nonneg_right hθj.1 ha.le
            rw [lt_div_iff₀ (by positivity)] at hk1
            have h2 : (1 - trialLevel (ηbar k) (θ k) j) * (8 * K * ‖F (x 0)‖ + 1) < δt := by
              have := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 8 * K * ‖F (x 0)‖ + 1)
              have h3 : θmin * ((1 - trialLevel (ηbar k) (θ k) j) * (8 * K * ‖F (x 0)‖ + 1)) < θmin * δt := by
                linarith
              exact lt_of_mul_lt_mul_left h3 hθb.1.le
            have h4 : 8 * K * (1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖ ≤
                8 * K * (1 - trialLevel (ηbar k) (θ k) j) * ‖F (x 0)‖ :=
              mul_le_mul_of_nonneg_left hf (by positivity)
            linarith
          obtain ⟨c, hc, hcev⟩ : ∃ c > 0, ∀ᶠ k in atTop, c ≤ 1 - trialLevel (ηbar k) (θ k) (m k) := by
            rcases hrun with ⟨hMR, _⟩ | ⟨hTL, _⟩
            · refine ⟨1 - ηmax, by linarith [hMR.ηmax_mem.2], ?_⟩
              filter_upwards [hm0] with k hk
              rw [hk]
              show 1 - ηmax ≤ 1 - ηbar k
              linarith [(hMR.ηbar_mem k).2]
            · obtain ⟨δu, hδu, hδu0, hHu⟩ := hH u hTL.tu_bounds.2.2
              have hρ : 0 < δu / (8 * K * ‖F (x 0)‖ + 1) := div_pos hδu (by positivity)
              have hev : ∀ᶠ k in atTop, trialLevel (ηbar (k+1)) (θ (k+1)) (m (k+1)) ≤
                  trialLevel (ηbar k) (θ k) (m k) := by
                filter_upwards [(tendsto_add_atTop_nat 1).eventually hm0,
                  h1η.eventually (gt_mem_nhds hρ),
                  hconv.eventually (Metric.ball_mem_nhds xstar hδu)] with k hk1 hk2 hk3
                have hmem : trialLevel (ηbar k) (θ k) (m k) ∈ Set.Icc (ηbar k) 1 :=
                  ⟨(hlev' k _ le_rfl).1, (hlev' k _ le_rfl).2.le⟩
                have hs := hsb k (lt_of_lt_of_le hk3 hδu0) _ hmem
                have ha : 0 ≤ 1 - trialLevel (ηbar k) (θ k) (m k) := by linarith [hmem.2]
                rw [lt_div_iff₀ (by positivity)] at hk2
                have h4 : 8 * K * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ ≤
                    8 * K * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x 0)‖ :=
                  mul_le_mul_of_nonneg_left (hf0 k) (by positivity)
                have hσ : ‖σ k (trialLevel (ηbar k) (θ k) (m k))‖ ≤ δu := by linarith
                have htr := hHu k hk3 _ hmem hσ
                rw [← hstep k] at htr
                have hup := hTL.update_trusted k htr
                have : trialLevel (ηbar (k+1)) (θ (k+1)) (m (k+1)) = ηbar (k+1) := by
                  rw [hk1]; rfl
                rw [this]
                exact hup.2
              obtain ⟨N, hN⟩ := eventually_atTop.mp hev
              refine ⟨1 - trialLevel (ηbar N) (θ N) (m N), by linarith [(hlev' N (m N) le_rfl).2], ?_⟩
              rw [eventually_atTop]
              refine ⟨N, fun n hn => ?_⟩
              have : trialLevel (ηbar n) (θ n) (m n) ≤ trialLevel (ηbar N) (θ N) (m N) := by
                induction n, hn using Nat.le_induction with
                | base => exact le_rfl
                | succ n hNn ih => exact (hN n hNn).trans ih
              linarith
          have hlt := h1η.eventually (gt_mem_nhds hc)
          obtain ⟨k, hk1, hk2⟩ := (hlt.and hcev).exists
          linarith
        refine ⟨hFz, hconv, ?_⟩
        have hℓ0 : ℓ = 0 := by rw [← hFl, hFz, norm_zero]
        rw [hℓ0] at hfl
        have hρ : 0 < δt / (8 * K + 1) := div_pos hδt (by positivity)
        filter_upwards [hfl.eventually (gt_mem_nhds hρ),
          hconv.eventually (Metric.ball_mem_nhds xstar hδt)] with k hk1 hk2
        have hmk : m k = 0 := by
          by_contra hmk
          have hb := hnobt k hk2 0 (Nat.pos_of_ne_zero hmk)
          have h0 : trialLevel (ηbar k) (θ k) 0 = ηbar k := rfl
          rw [h0] at hb
          have := (hηbar k).1
          rw [lt_div_iff₀ (by positivity)] at hk1
          have hfn := norm_nonneg (F (x k))
          have h6 : 0 ≤ 8 * K * ηbar k * ‖F (x k)‖ := mul_nonneg (mul_nonneg (by positivity) this) hfn
          have h7 : 8 * K * (1 - ηbar k) * ‖F (x k)‖ = 8 * K * ‖F (x k)‖ - 8 * K * ηbar k * ‖F (x k)‖ := by ring
          linarith
        rw [hmk]
        rfl

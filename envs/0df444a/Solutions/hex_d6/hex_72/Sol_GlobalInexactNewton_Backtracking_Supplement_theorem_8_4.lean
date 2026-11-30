-- Prove2me | solution 1 for GlobalInexactNewton.Backtracking.Supplement.theorem_8_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:51.296006+00:00
-- url     : https://prove2.me/submissions/e6503063-cfe3-4b56-bb8d-58ff20c9544a

import Mathlib
import Definitions.hex_26.hex_f1.Def_GlobalInexactNewton_Backtracking_Method
import Definitions.hex_99.hex_4c.Def_GlobalInexactNewton_Backtracking_Supplement_EqualityCurves
import Definitions.hex_98.hex_da.Def_GlobalInexactNewton_Backtracking_Supplement_ResidualCurve
import Definitions.hex_ee.hex_3c.Def_GlobalInexactNewton_Backtracking_Supplement_Nonorthogonality

open GlobalInexactNewton
open GlobalInexactNewton.Backtracking
open GlobalInexactNewton.Backtracking.Supplement

open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (F : E → E) (hF : ContDiff ℝ 1 F)
    (t u θmin θmax : ℝ) (x : ℕ → E) (ηbar : ℕ → ℝ)
    (σ : ℕ → ℝ → E) (θ : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (K : E → ℕ → Submodule ℝ E) (z : ℕ → ℕ → E) (q : ℕ → ℕ → ℕ) (N : ℕ → ℕ)
    (hrun : IsECTLRun F t u θmin θmax x ηbar σ θ m)
    (hcurve : ∀ k, IsResidualCurve F (x k) (ηbar k) (σ k) (K (x k)) (z k) (q k) (N k))
    (xstar : E) (hcluster : MapClusterPt xstar atTop x)
    (hinv : (fderiv ℝ F xstar).IsInvertible)
    (hnonorth : Nonorthogonality F xstar (fun y => K y 1)) :
    F xstar = 0 ∧ Tendsto x atTop (𝓝 xstar) ∧
      ∀ᶠ k in atTop, trialLevel (ηbar k) (θ k) (m k) = ηbar k := by
        obtain ⟨htl, -⟩ := hrun
        obtain ⟨ht0, htu, hu1⟩ := htl.tu_bounds
        obtain ⟨hθ0, hθlt, hθ1⟩ := htl.θ_bounds
        -- levels
        have hlev : ∀ k, ηbar k ∈ Set.Ico (0 : ℝ) 1 → ∀ j ≤ m k,
            trialLevel (ηbar k) (θ k) j ∈ Set.Ico (ηbar k) 1 := by
          intro k hk j
          induction j with
          | zero => intro _; exact ⟨le_refl _, hk.2⟩
          | succ j ih =>
            intro hj
            have h1 := ih (by omega)
            have h2 := htl.θ_mem k j (by omega)
            have h3 : 0 < θ k j := lt_of_lt_of_le hθ0 h2.1
            have h4 : θ k j ≤ 1 := le_trans h2.2 hθ1.le
            have h5 : 0 < 1 - trialLevel (ηbar k) (θ k) j := by linarith [h1.2]
            simp only [trialLevel]
            constructor
            · have := mul_le_of_le_one_left h5.le h4
              linarith [h1.1]
            · linarith [mul_pos h3 h5]
        have hbar : ∀ k, ηbar k ∈ Set.Ico (0 : ℝ) 1 := by
          intro k
          induction k with
          | zero => exact htl.ηbar_zero_mem
          | succ k ih =>
            have h1 := hlev k ih (m k) le_rfl
            by_cases h : ‖F (x (k + 1))‖ ≤ (1 - u * (1 - trialLevel (ηbar k) (θ k) (m k))) * ‖F (x k)‖
            · have h2 := htl.update_trusted k h
              exact ⟨h2.1, lt_of_le_of_lt h2.2 h1.2⟩
            · have h2 := htl.update_untrusted k h
              refine ⟨h2.1, lt_of_le_of_lt h2.2 ?_⟩
              have : 0 < 1 - trialLevel (ηbar k) (θ k) (m k) := by linarith [h1.2]
              linarith [mul_pos hθ0 this]
        -- geometry of residual minimizer
        have horth : ∀ g p : E, (∀ α : ℝ, ‖g + p‖ ≤ ‖g + α • p‖) → ‖g‖ ^ 2 = ‖g + p‖ ^ 2 + ‖p‖ ^ 2 := by
          intro g p h
          have hc : inner ℝ (g + p) p = (0 : ℝ) := by
            set c : ℝ := inner ℝ (g + p) p with hcdef
            have hP : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
            have h1 := h (1 + -c / (‖p‖ ^ 2 + 1))
            have h2 : g + (1 + -c / (‖p‖ ^ 2 + 1)) • p = (g + p) + (-c / (‖p‖ ^ 2 + 1)) • p := by
              rw [add_smul, one_smul]; abel
            rw [h2] at h1
            have h3 : ‖g + p‖ ^ 2 ≤ ‖(g + p) + (-c / (‖p‖ ^ 2 + 1)) • p‖ ^ 2 := by
              gcongr
            rw [norm_add_sq_real (g + p), inner_smul_right, ← hcdef, norm_smul, mul_pow, Real.norm_eq_abs,
              sq_abs] at h3
            have h4 : 0 ≤ (2 * (-c / (‖p‖ ^ 2 + 1) * c) + (-c / (‖p‖ ^ 2 + 1)) ^ 2 * ‖p‖ ^ 2)
                * (‖p‖ ^ 2 + 1) ^ 2 := mul_nonneg (by linarith) (by positivity)
            have h5 : (2 * (-c / (‖p‖ ^ 2 + 1) * c) + (-c / (‖p‖ ^ 2 + 1)) ^ 2 * ‖p‖ ^ 2)
                * (‖p‖ ^ 2 + 1) ^ 2 = - (c ^ 2 * (‖p‖ ^ 2 + 2)) := by
              field_simp
              ring
            rw [h5] at h4
            have h6 : c ^ 2 ≤ 0 := by
              have := mul_nonneg (sq_nonneg c) hP
              linarith [mul_add (c ^ 2) (‖p‖ ^ 2) 2]
            exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h6 (sq_nonneg c))
          have h1 : g = (g + p) - p := by abel
          have h2 : ‖(g + p) - p‖ ^ 2 = ‖g + p‖ ^ 2 + ‖p‖ ^ 2 := by
            rw [norm_sub_sq_real, hc]; ring
          rwa [← h1] at h2
        have hangle : ∀ g w : E, ∀ lam : ℝ, 0 < lam → w ≠ 0 → lam ≤ |inner ℝ g w| / (‖g‖ * ‖w‖) → g ≠ 0 →
            ∃ α : ℝ, ‖g + α • w‖ ^ 2 ≤ (1 - lam ^ 2) * ‖g‖ ^ 2 := by
          intro g w lam hlam hw h hg
          have hgp : 0 < ‖g‖ := norm_pos_iff.2 hg
          have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw
          rw [le_div_iff₀ (by positivity)] at h
          set c : ℝ := inner ℝ g w with hcdef
          refine ⟨-c / ‖w‖ ^ 2, ?_⟩
          rw [norm_add_sq_real, inner_smul_right, ← hcdef, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          have h1 : ‖g‖ ^ 2 + 2 * (-c / ‖w‖ ^ 2 * c) + (-c / ‖w‖ ^ 2) ^ 2 * ‖w‖ ^ 2
              = ‖g‖ ^ 2 - c ^ 2 / ‖w‖ ^ 2 := by
            field_simp
            ring
          rw [h1]
          have h2 : (lam * (‖g‖ * ‖w‖)) ^ 2 ≤ |c| ^ 2 := by gcongr
          rw [sq_abs] at h2
          have h3 : lam ^ 2 * ‖g‖ ^ 2 ≤ c ^ 2 / ‖w‖ ^ 2 := by
            rw [le_div_iff₀ (by positivity)]; linarith [mul_pow lam (‖g‖ * ‖w‖) 2, mul_pow ‖g‖ ‖w‖ 2, mul_assoc (lam ^ 2) (‖g‖ ^ 2) (‖w‖ ^ 2), congrArg (fun a => lam ^ 2 * a) (mul_pow ‖g‖ ‖w‖ 2)]
          linarith
        -- bound on the image
        obtain ⟨δ0, hδ0, lam, hlam, hno⟩ := hnonorth
        have himg : ∀ k, x k ∈ Metric.ball xstar δ0 → ∀ η ∈ Set.Icc (ηbar k) 1,
            ‖fderiv ℝ F (x k) (σ k η)‖ ≤ (2 / lam + 4 / lam ^ 2) * (1 - η) * ‖F (x k)‖ := by
          intro k hk η hη
          have hη0 : 0 ≤ η := le_trans (hbar k).1 hη.1
          have h1η : 0 ≤ 1 - η := by linarith [hη.2]
          have hsqle : η ^ 2 ≤ η := by
            rw [pow_two]; exact mul_le_of_le_one_left hη0 hη.2
          have hη2 : 0 ≤ 1 - η ^ 2 := by linarith
          have hη22 : 1 - η ^ 2 ≤ 2 * (1 - η) := by linarith [sq_nonneg (1 - η), sub_sq 1 η]
          rcases hcurve k with ⟨hz, hs⟩ | ⟨hFx, hmeth, hN, hq0, hqlt, -, -, -, hseg⟩
          · rw [hs η hη, hz]; simp
          · obtain ⟨z0, hz0, hAz0, hang⟩ := hno (x k) hk hFx
            obtain ⟨hK0, hzz, hmono, hmin⟩ := hmeth
            have hinx := htl.curve k η hη
            unfold InexactNewtonCond at hinx
            have hq1 : 1 ≤ q k 1 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hqlt 0 hN))
            obtain ⟨hmem, hopt⟩ := hmin (q k 1)
            have hseg0 := hseg 0 hN η
            unfold residualAngle at hang
            unfold retainedLevel residualSegment at hseg0
            simp only [hq0, hzz, zero_add, map_zero, add_zero, sub_zero, norm_neg, smul_zero] at hseg0
            simp only [zero_add] at hopt
            generalize fderiv ℝ F (x k) = A at *
            generalize F (x k) = g at *
            have hgp : 0 < ‖g‖ := norm_pos_iff.2 hFx
            have hn : ∀ v : E, ‖-g - v‖ = ‖g + v‖ := by
              intro v; rw [← norm_neg]; congr 1; abel
            simp only [hn] at hopt hseg0
            set p := A (z k (q k 1)) with hp
            have hpy := horth g p (by
              intro α
              have := hopt (α • z k (q k 1)) (Submodule.smul_mem _ _ hmem)
              rwa [map_smul, ← hp] at this)
            obtain ⟨α, hα⟩ := hangle g (A z0) lam hlam hAz0 hang hFx
            have hlow : ‖g + p‖ ^ 2 ≤ (1 - lam ^ 2) * ‖g‖ ^ 2 := by
              have h1 := hopt (α • z0) (Submodule.smul_mem _ _ (hmono hq1 hz0))
              rw [map_smul] at h1
              refine le_trans ?_ hα
              gcongr
            have hpl : lam * ‖g‖ ≤ ‖p‖ := by
              apply le_of_sq_le_sq ?_ (norm_nonneg _)
              rw [mul_pow]
              linarith [sub_mul 1 (lam ^ 2) (‖g‖ ^ 2)]
            have hpp : 0 < ‖p‖ := lt_of_lt_of_le (by positivity) hpl
            rw [div_self hgp.ne'] at hseg0
            by_cases hcase : ‖g + p‖ / ‖g‖ ≤ η
            · rw [hseg0 ⟨max_le hη.1 hcase, hη.2⟩]
              set X := ((η * ‖g‖) ^ 2 - ‖g + p‖ ^ 2) / (‖g‖ ^ 2 - ‖g + p‖ ^ 2) with hX
              have hXe : 1 - X = (1 - η ^ 2) * ‖g‖ ^ 2 / ‖p‖ ^ 2 := by
                have e : ‖g‖ ^ 2 - ‖g + p‖ ^ 2 = ‖p‖ ^ 2 := by linarith
                rw [hX, e, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
                linarith
              have hX1 : X ≤ 1 := by
                have : 0 ≤ 1 - X := by
                  rw [hXe]
                  exact div_nonneg (mul_nonneg hη2 (sq_nonneg _)) (sq_nonneg _)
                linarith
              have hs1 : Real.sqrt X ≤ 1 := Real.sqrt_le_one.2 hX1
              have hsX : X ≤ Real.sqrt X := by
                by_cases h : 0 ≤ X
                · apply Real.le_sqrt_of_sq_le; rw [pow_two]; exact mul_le_of_le_one_left h hX1
                · linarith [Real.sqrt_nonneg X]
              rw [map_smul, ← hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
              have h1 : (1 - Real.sqrt X) * ‖p‖ * (lam * ‖g‖) ≤ 2 * (1 - η) * ‖g‖ * ‖g‖ := by
                calc (1 - Real.sqrt X) * ‖p‖ * (lam * ‖g‖) ≤ (1 - Real.sqrt X) * ‖p‖ * ‖p‖ := by
                      apply mul_le_mul_of_nonneg_left hpl
                      exact mul_nonneg (by linarith) hpp.le
                  _ = (1 - Real.sqrt X) * ‖p‖ ^ 2 := by ring
                  _ ≤ (1 - X) * ‖p‖ ^ 2 := by
                      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                  _ = (1 - η ^ 2) * ‖g‖ ^ 2 := by
                      rw [hXe, div_mul_cancel₀ _ (by positivity)]
                  _ ≤ 2 * (1 - η) * ‖g‖ * ‖g‖ := by
                      rw [mul_assoc, ← pow_two]
                      exact mul_le_mul_of_nonneg_right hη22 (sq_nonneg _)
              have h2 : (1 - Real.sqrt X) * ‖p‖ * lam ≤ 2 * (1 - η) * ‖g‖ := by
                apply le_of_mul_le_mul_right _ hgp
                linarith
              have h3 : (1 - Real.sqrt X) * ‖p‖ ≤ 2 * (1 - η) * ‖g‖ / lam := by
                rw [le_div_iff₀ hlam]; exact h2
              have h4 : 2 * (1 - η) * ‖g‖ / lam = 2 / lam * (1 - η) * ‖g‖ := by ring
              have h5 : 0 ≤ 4 / lam ^ 2 * (1 - η) * ‖g‖ := by positivity
              linarith
            · push Not at hcase
              rw [lt_div_iff₀ hgp] at hcase
              have h1 : (η * ‖g‖) ^ 2 ≤ ‖g + p‖ ^ 2 := by gcongr
              have h2 : η ^ 2 ≤ 1 - lam ^ 2 := by
                apply le_of_mul_le_mul_right _ (show 0 < ‖g‖ ^ 2 by positivity)
                linarith [mul_pow η ‖g‖ 2]
              have h3 : lam ^ 2 ≤ 2 * (1 - η) := by linarith
              have h4 : 2 ≤ 4 / lam ^ 2 * (1 - η) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
                linarith
              have h5 : ‖A (σ k η)‖ ≤ 2 * ‖g‖ := by
                have h := norm_sub_le (g + A (σ k η)) g
                rw [add_sub_cancel_left] at h
                linarith [mul_le_of_le_one_left hgp.le hη.2]
              have h6 : 0 ≤ 2 / lam * (1 - η) * ‖g‖ := by positivity
              have h7 : 2 * ‖g‖ ≤ 4 / lam ^ 2 * (1 - η) * ‖g‖ :=
                mul_le_mul_of_nonneg_right h4 hgp.le
              linarith
        -- uniform bound on inverse
        have hcontD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
        have hDnear : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball xstar δ, ‖fderiv ℝ F y - fderiv ℝ F xstar‖ < ε := by
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hcontD.continuousAt ε hε
          exact ⟨δ, hδ, fun y hy => by rw [← dist_eq_norm]; exact h hy⟩
        set c : ℝ := ‖(fderiv ℝ F xstar).inverse‖ + 1 with hcdef
        have hc : 0 < c := by positivity
        have hcinv : ∀ v, ‖v‖ ≤ c * ‖fderiv ℝ F xstar v‖ := by
          intro v
          calc ‖v‖ = ‖(fderiv ℝ F xstar).inverse (fderiv ℝ F xstar v)‖ := by
                rw [ContinuousLinearMap.IsInvertible.inverse_apply_self hinv]
            _ ≤ ‖(fderiv ℝ F xstar).inverse‖ * ‖fderiv ℝ F xstar v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ c * ‖fderiv ℝ F xstar v‖ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); linarith
        obtain ⟨δ1, hδ1, hD1⟩ := hDnear (1 / (2 * c)) (by positivity)
        have hcinv2 : ∀ y ∈ Metric.ball xstar δ1, ∀ v, ‖v‖ ≤ 2 * c * ‖fderiv ℝ F y v‖ := by
          intro y hy v
          have h1 : ‖(fderiv ℝ F y - fderiv ℝ F xstar) v‖ ≤ 1 / (2 * c) * ‖v‖ :=
            le_trans (ContinuousLinearMap.le_opNorm _ _)
              (mul_le_mul_of_nonneg_right (hD1 y hy).le (norm_nonneg _))
          have h2 : ‖fderiv ℝ F xstar v‖ ≤ ‖fderiv ℝ F y v‖ + ‖(fderiv ℝ F y - fderiv ℝ F xstar) v‖ := by
            have := norm_sub_le (fderiv ℝ F y v) ((fderiv ℝ F y - fderiv ℝ F xstar) v)
            simpa using this
          have h3 := hcinv v
          have h4 : c * ‖fderiv ℝ F xstar v‖ ≤ c * (‖fderiv ℝ F y v‖ + 1 / (2 * c) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (by linarith) hc.le
          have h5 : c * (‖fderiv ℝ F y v‖ + 1 / (2 * c) * ‖v‖) = c * ‖fderiv ℝ F y v‖ + ‖v‖ / 2 := by
            field_simp
          linarith
        obtain ⟨Γ, hΓ, hΓb⟩ : ∃ Γ > 0, ∀ k, x k ∈ Metric.ball xstar (min δ0 δ1) →
            ∀ η ∈ Set.Icc (ηbar k) 1, ‖σ k η‖ ≤ Γ * (1 - η) * ‖F (x k)‖ := by
          refine ⟨2 * c * (2 / lam + 4 / lam ^ 2), by positivity, ?_⟩
          intro k hk η hη
          have hk0 := Metric.ball_subset_ball (min_le_left δ0 δ1) hk
          have hk1 := Metric.ball_subset_ball (min_le_right δ0 δ1) hk
          have h1 := hcinv2 _ hk1 (σ k η)
          have h2 := mul_le_mul_of_nonneg_left (himg k hk0 η hη) (show 0 ≤ 2 * c by positivity)
          linarith
        -- sufficient decrease for small steps
        obtain ⟨δ2, hδ2, hδ2le, hgood⟩ : ∃ δ2 > 0, δ2 ≤ min δ0 δ1 ∧
            ∀ k, x k ∈ Metric.ball xstar δ2 → ∀ η ∈ Set.Icc (ηbar k) 1, ‖σ k η‖ < δ2 →
            ‖F (x k + σ k η)‖ ≤ (1 - u * (1 - η)) * ‖F (x k)‖ := by
          set ε : ℝ := (1 - u) / (2 * Γ) with hε
          have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
          have hstrict : HasStrictFDerivAt F (fderiv ℝ F xstar) xstar :=
            hF.contDiffAt.hasStrictFDerivAt one_ne_zero
          have hst := (hasStrictFDerivAt_iff_isLittleO.1 hstrict).def hεpos
          rw [Metric.eventually_nhds_iff] at hst
          obtain ⟨d, hd, hst⟩ := hst
          obtain ⟨δ', hδ', hD'⟩ := hDnear ε hεpos
          have hmpos : 0 < min (min δ0 δ1) (min (d / 2) δ') := by positivity
          refine ⟨min (min δ0 δ1) (min (d / 2) δ'), hmpos, min_le_left _ _, ?_⟩
          intro k hk η hη hσs
          rw [Metric.mem_ball] at hk
          have hk1 : x k ∈ Metric.ball xstar (min δ0 δ1) :=
            Metric.mem_ball.2 (lt_of_lt_of_le hk (min_le_left _ _))
          have hk2 : dist (x k) xstar < d / 2 :=
            lt_of_lt_of_le hk (le_trans (min_le_right _ _) (min_le_left _ _))
          have hk3 : x k ∈ Metric.ball xstar δ' :=
            Metric.mem_ball.2 (lt_of_lt_of_le hk (le_trans (min_le_right _ _) (min_le_right _ _)))
          have hs2 : ‖σ k η‖ < d / 2 :=
            lt_of_lt_of_le hσs (le_trans (min_le_right _ _) (min_le_left _ _))
          have h1 := @hst (x k + σ k η, x k) (by
            rw [Prod.dist_eq]
            apply max_lt
            · have := dist_triangle (x k + σ k η) (x k) xstar
              have h' : dist (x k + σ k η) (x k) = ‖σ k η‖ := by simp [dist_eq_norm]
              simp only
              linarith
            · simp only; linarith)
          simp only [add_sub_cancel_left] at h1
          have h2 : ‖(fderiv ℝ F (x k) - fderiv ℝ F xstar) (σ k η)‖ ≤ ε * ‖σ k η‖ :=
            le_trans (ContinuousLinearMap.le_opNorm _ _)
              (mul_le_mul_of_nonneg_right (hD' _ hk3).le (norm_nonneg _))
          have h3 := htl.curve k η hη
          unfold InexactNewtonCond at h3
          have h4 : F (x k + σ k η) = (F (x k) + fderiv ℝ F (x k) (σ k η))
              + (F (x k + σ k η) - F (x k) - fderiv ℝ F xstar (σ k η))
              - (fderiv ℝ F (x k) - fderiv ℝ F xstar) (σ k η) := by
            rw [sub_apply]; abel
          have h5 : ‖F (x k + σ k η)‖ ≤ η * ‖F (x k)‖ + ε * ‖σ k η‖ + ε * ‖σ k η‖ := by
            rw [h4]
            refine le_trans (norm_sub_le _ _) ?_
            refine add_le_add (le_trans (norm_add_le _ _) ?_) h2
            exact add_le_add h3 h1
          have h6 := mul_le_mul_of_nonneg_left (hΓb k hk1 η hη) hεpos.le
          have h7 : ε * (Γ * (1 - η) * ‖F (x k)‖) = (1 - u) / 2 * (1 - η) * ‖F (x k)‖ := by
            rw [hε]; field_simp
          rw [h7] at h6
          linarith
        -- monotone residuals
        have hηk : ∀ k, trialLevel (ηbar k) (θ k) (m k) ∈ Set.Ico (ηbar k) 1 :=
          fun k => hlev k (hbar k) (m k) le_rfl
        have hdec : ∀ k, t * ((1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖)
            ≤ ‖F (x k)‖ - ‖F (x (k + 1))‖ := by
          intro k
          have h := htl.accepted k
          unfold SuffDecrease at h
          rw [← htl.step k] at h
          linarith
        have hanti : Antitone (fun k => ‖F (x k)‖) := by
          apply antitone_nat_of_succ_le
          intro k
          have h1 := hdec k
          have h2 : 0 ≤ t * ((1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖) := by
            have : 0 ≤ 1 - trialLevel (ηbar k) (θ k) (m k) := by linarith [(hηk k).2]
            positivity
          linarith
        obtain ⟨finf, hfinf⟩ : ∃ l, Tendsto (fun k => ‖F (x k)‖) atTop (𝓝 l) :=
          ⟨_, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩⟩
        have hstepb : ∀ k, x k ∈ Metric.ball xstar (min δ0 δ1) →
            ‖x (k + 1) - x k‖ ≤ Γ / t * (‖F (x k)‖ - ‖F (x (k + 1))‖) := by
          intro k hk
          have h1 := hΓb k hk _ (Set.Ico_subset_Icc_self (hηk k))
          rw [htl.step k, add_sub_cancel_left]
          have h2 := mul_le_mul_of_nonneg_left (hdec k) (show 0 ≤ Γ / t by positivity)
          rw [← htl.step k]
          have h3 : Γ / t * (t * ((1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖))
              = Γ * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ := by field_simp
          linarith
        -- convergence
        have hconv : Tendsto x atTop (𝓝 xstar) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          set r := min (ε / 2) (min δ0 δ1 / 2) with hr
          have hrpos : 0 < r := by positivity
          have hfc : ∀ᶠ k in atTop, Γ / t * (‖F (x k)‖ - finf) < r := by
            have : Tendsto (fun k => Γ / t * (‖F (x k)‖ - finf)) atTop (𝓝 (Γ / t * (finf - finf))) :=
              (hfinf.sub_const _).const_mul _
            rw [sub_self, mul_zero] at this
            exact this.eventually_lt_const hrpos
          have hfreq : ∃ᶠ k in atTop, x k ∈ Metric.ball xstar r :=
            hcluster.frequently (Metric.ball_mem_nhds _ hrpos)
          obtain ⟨k0, hk0, hk0'⟩ := (hfreq.and_eventually hfc).exists
          have hge : ∀ k, finf ≤ ‖F (x k)‖ := fun k => hanti.le_of_tendsto hfinf k
          have hΓt : 0 < Γ / t := by positivity
          have hr1 : r + r ≤ ε := by have := min_le_left (ε / 2) (min δ0 δ1 / 2); linarith
          have hr2 : r + r ≤ min δ0 δ1 := by have := min_le_right (ε / 2) (min δ0 δ1 / 2); linarith
          have hind : ∀ n, dist (x (k0 + n)) xstar < r + Γ / t * (‖F (x k0)‖ - ‖F (x (k0 + n))‖) := by
            intro n
            induction n with
            | zero => simpa using hk0
            | succ n ih =>
              have h1 : Γ / t * (‖F (x k0)‖ - ‖F (x (k0 + n))‖) ≤ Γ / t * (‖F (x k0)‖ - finf) :=
                mul_le_mul_of_nonneg_left (by linarith [hge (k0 + n)]) hΓt.le
              have h2 := hstepb (k0 + n) (Metric.mem_ball.2 (by linarith))
              have h3 := dist_triangle (x (k0 + n + 1)) (x (k0 + n)) xstar
              rw [dist_eq_norm (x (k0 + n + 1)) (x (k0 + n))] at h3
              rw [← add_assoc]
              linarith
          refine ⟨k0, fun n hn => ?_⟩
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
          have h1 : Γ / t * (‖F (x k0)‖ - ‖F (x (k0 + j))‖) ≤ Γ / t * (‖F (x k0)‖ - finf) :=
            mul_le_mul_of_nonneg_left (by linarith [hge (k0 + j)]) hΓt.le
          linarith [hind j]
        -- (1-η_k) f_k → 0
        have hdiff : Tendsto (fun k => ‖F (x k)‖ - ‖F (x (k + 1))‖) atTop (𝓝 0) := by
          have := hfinf.sub (hfinf.comp (tendsto_add_atTop_nat 1))
          simpa using this
        have hsmall : ∀ ε > 0, ∀ᶠ k in atTop,
            Γ * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ < ε := by
          intro ε hε
          have h1 : Tendsto (fun k => Γ / t * (‖F (x k)‖ - ‖F (x (k + 1))‖)) atTop (𝓝 0) := by
            simpa using hdiff.const_mul (Γ / t)
          filter_upwards [h1.eventually_lt_const hε] with k hk
          have h2 := mul_le_mul_of_nonneg_left (hdec k) (show 0 ≤ Γ / t by positivity)
          have h3 : Γ / t * (t * ((1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖))
              = Γ * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ := by field_simp
          linarith
        have hnear : ∀ᶠ k in atTop, x k ∈ Metric.ball xstar δ2 :=
          hconv.eventually (Metric.ball_mem_nhds _ hδ2)
        have hm0 : ∀ᶠ k in atTop, m k = 0 := by
          filter_upwards [hnear, hsmall (θmin * δ2) (by positivity)] with k hk hsm
          by_contra hne
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
          have hjlt : j < m k := by omega
          have hrej := htl.rejected k j hjlt
          have hlj := hlev k (hbar k) j hjlt.le
          have hθj := htl.θ_mem k j hjlt
          rw [hj] at hsm
          simp only [trialLevel] at hsm
          apply hrej
          unfold SuffDecrease
          have hl1 : 0 < 1 - trialLevel (ηbar k) (θ k) j := by linarith [hlj.2]
          have hlt : Γ * (1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖ < δ2 := by
            have h1 : θmin * (Γ * (1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖) ≤
                θ k j * (Γ * (1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖) :=
              mul_le_mul_of_nonneg_right hθj.1 (by positivity)
            have h2 : θmin * (Γ * (1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖) < θmin * δ2 := by
              linarith
            exact lt_of_mul_lt_mul_left h2 hθ0.le
          have hb := hΓb k (Metric.ball_subset_ball hδ2le hk) _ (Set.Ico_subset_Icc_self hlj)
          have hg := hgood k hk _ (Set.Ico_subset_Icc_self hlj) (lt_of_le_of_lt hb hlt)
          refine le_trans hg (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          have := mul_le_mul_of_nonneg_right htu hl1.le
          linarith
        have htrust : ∀ᶠ k in atTop, ηbar (k + 1) ≤ trialLevel (ηbar k) (θ k) (m k) := by
          filter_upwards [hnear, hsmall δ2 hδ2] with k hk hsm
          have hl := Set.Ico_subset_Icc_self (hηk k)
          have hb := hΓb k (Metric.ball_subset_ball hδ2le hk) _ hl
          have hg := hgood k hk _ hl (lt_of_le_of_lt hb hsm)
          rw [← htl.step k] at hg
          exact (htl.update_trusted k hg).2
        have hfin : ∀ᶠ k in atTop, trialLevel (ηbar k) (θ k) (m k) = ηbar k := by
          filter_upwards [hm0] with k hk
          rw [hk]; rfl
        refine ⟨?_, hconv, hfin⟩
        obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hfin.and htrust)
        have hmono : ∀ n, ηbar (k0 + n) ≤ ηbar k0 := by
          intro n
          induction n with
          | zero => exact le_rfl
          | succ n ih =>
            obtain ⟨h1, h2⟩ := hk0 (k0 + n) (by omega)
            rw [h1] at h2
            exact h2.trans ih
        have hc0 : 0 < 1 - ηbar k0 := by linarith [(hbar k0).2]
        have hf0 : Tendsto (fun k => ‖F (x k)‖) atTop (𝓝 0) := by
          have hup : Tendsto (fun k => 1 / (t * (1 - ηbar k0)) * (‖F (x k)‖ - ‖F (x (k + 1))‖))
              atTop (𝓝 0) := by
            simpa using hdiff.const_mul (1 / (t * (1 - ηbar k0)))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
            (Eventually.of_forall fun k => norm_nonneg _) ?_
          filter_upwards [eventually_ge_atTop k0] with k hk
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
          have h1 := hdec (k0 + n)
          rw [(hk0 (k0 + n) (by omega)).1] at h1
          have h2 : t * ((1 - ηbar k0) * ‖F (x (k0 + n))‖) ≤
              t * ((1 - ηbar (k0 + n)) * ‖F (x (k0 + n))‖) := by
            apply mul_le_mul_of_nonneg_left _ ht0.le
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            linarith [hmono n]
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
          linarith
        have hlimF : Tendsto (fun k => ‖F (x k)‖) atTop (𝓝 ‖F xstar‖) :=
          ((hF.continuous.tendsto xstar).comp hconv).norm
        exact norm_eq_zero.1 (tendsto_nhds_unique hlimF hf0)

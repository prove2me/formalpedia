-- Prove2me | solution 1 for FiniteEnergyPlane.diskJet2_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:16:42.442261+00:00
-- url     : https://prove2.me/submissions/80b82a52-09cc-4492-9fc6-d854fa1b22b2

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The `L⁴` 2-jet is linear on maps smooth on the closed unit disk. -/
theorem solution (f g : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hg : ContDiffOn ℝ ∞ g (closedBall 0 1)) (a b : ℝ) :
    diskJet2 (a • f + b • g) = a • diskJet2 f + b • diskJet2 g := by
  have key : ∀ {X : Type} [NormedAddCommGroup X] (f g : ℂ → X), f =ᵐ[diskMeasure] g →
      diskLpOrZero f = diskLpOrZero g := by
    intro X _ f g hfg
    unfold diskLpOrZero
    by_cases hf : MemLp f 4 diskMeasure
    · have hg : MemLp g 4 diskMeasure := hf.ae_eq hfg
      rw [dif_pos hf, dif_pos hg]
      exact MemLp.toLp_congr hf hg hfg
    · have hg : ¬ MemLp g 4 diskMeasure := fun hg => hf (hg.ae_eq hfg.symm)
      rw [dif_neg hf, dif_neg hg]
  have lin : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u v w : ℂ → Y),
      MemLp u 4 diskMeasure → MemLp v 4 diskMeasure → w =ᵐ[diskMeasure] a • u + b • v →
      diskLpOrZero w = a • diskLpOrZero u + b • diskLpOrZero v := by
    intro Y _ _ u v w hu hv hw
    rw [key w _ hw]
    unfold diskLpOrZero
    rw [dif_pos ((hu.const_smul a).add (hv.const_smul b)), dif_pos hu, dif_pos hv,
      MemLp.toLp_add (hu.const_smul a) (hv.const_smul b), MemLp.toLp_const_smul, MemLp.toLp_const_smul]
  have hU : UniqueDiffOn ℝ (closedBall (0:ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0:ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  haveI : IsFiniteMeasure diskMeasure := ⟨by
    simp only [diskMeasure, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hnh : ∀ x ∈ ball (0:ℂ) 1, closedBall (0:ℂ) 1 ∈ nhds x := fun x hx =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hmemj : ∀ (j : ℕ) (h : ℂ → V 1), ContDiffOn ℝ ∞ h (closedBall 0 1) →
      MemLp (iteratedFDeriv ℝ j h) 4 diskMeasure := by
    intro j h hh
    have hm : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    have hcont : ContinuousOn (iteratedFDerivWithin ℝ j h (closedBall 0 1)) (closedBall 0 1) :=
      hh.continuousOn_iteratedFDerivWithin hm hU
    have heq : ∀ x ∈ ball (0:ℂ) 1,
        iteratedFDerivWithin ℝ j h (closedBall 0 1) x = iteratedFDeriv ℝ j h x := fun x hx =>
      iteratedFDerivWithin_eq_iteratedFDeriv hU ((hh.contDiffAt (hnh x hx)).of_le hm)
        (ball_subset_closedBall hx)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hcont
    have hcont' : ContinuousOn (iteratedFDeriv ℝ j h) (ball 0 1) :=
      (hcont.mono ball_subset_closedBall).congr (fun x hx => (heq x hx).symm)
    refine MemLp.of_bound (hcont'.aestronglyMeasurable measurableSet_ball) C ?_
    refine ae_restrict_of_forall_mem measurableSet_ball (fun x hx => ?_)
    rw [← heq x hx]
    exact hC x (ball_subset_closedBall hx)
  have hmem0 : ∀ (h : ℂ → V 1), ContDiffOn ℝ ∞ h (closedBall 0 1) → MemLp h 4 diskMeasure := by
    intro h hh
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hh.continuousOn
    refine MemLp.of_bound ((hh.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) C ?_
    exact ae_restrict_of_forall_mem measurableSet_ball (fun x hx => hC x (ball_subset_closedBall hx))
  have hD : ∀ j : ℕ, iteratedFDeriv ℝ j (a • f + b • g) =ᵐ[diskMeasure]
      a • iteratedFDeriv ℝ j f + b • iteratedFDeriv ℝ j g := by
    intro j
    have hm : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    refine ae_restrict_of_forall_mem measurableSet_ball (fun x hx => ?_)
    have hfx : ContDiffAt ℝ j f x := (hf.contDiffAt (hnh x hx)).of_le hm
    have hgx : ContDiffAt ℝ j g x := (hg.contDiffAt (hnh x hx)).of_le hm
    have h1 : ContDiffAt ℝ j (a • f) x := hfx.const_smul a
    have h2 : ContDiffAt ℝ j (b • g) x := hgx.const_smul b
    rw [iteratedFDeriv_add_apply h1 h2,
      iteratedFDeriv_const_smul_apply hfx, iteratedFDeriv_const_smul_apply hgx]
    rfl
  unfold diskJet2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact lin f g _ (hmem0 f hf) (hmem0 g hg) (Filter.EventuallyEq.refl _ _)
  · exact lin _ _ _ (hmemj 1 f hf) (hmemj 1 g hg) (hD 1)
  · exact lin _ _ _ (hmemj 2 f hf) (hmemj 2 g hg) (hD 2)



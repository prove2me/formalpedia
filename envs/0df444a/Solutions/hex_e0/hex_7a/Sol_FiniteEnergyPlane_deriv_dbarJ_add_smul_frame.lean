-- Prove2me | solution 1 for FiniteEnergyPlane.deriv_dbarJ_add_smul_frame
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T21:25:28.653388+00:00
-- url     : https://prove2.me/submissions/383b3d14-8089-4609-8bf1-32bea2be54bf

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_58.hex_0d.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul
import Theorems.hex_ab.hex_d0.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul_fderiv
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The linearized operator applied to a field written in the frame `(Du₀, N)`. -/
theorem krc_frame_identity (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (z₀ : ℂ) (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiffOn ℝ ∞ N (closedBall 0 1))
    (hNJ : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
        N z (Complex.I * ν) = Jtilde H J₀ (u₀ z) (N z ν))
    (a b : ℂ → ℂ) (has : ContDiffOn ℝ ∞ a (closedBall 0 1))
    (hbs : ContDiffOn ℝ ∞ b (closedBall 0 1)) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀)
        (u₀ + τ • fun w => fderivWithin ℝ u₀ (closedBall 0 1) w (a w) + N w (b w)) z) 0 =
      fderivWithin ℝ u₀ (closedBall 0 1) z (ds a z + Complex.I * dt a z) +
        N z (ds b z + Complex.I * dt b z) +
        (fderivWithin ℝ N (closedBall 0 1) z 1 +
          (Jtilde H J₀ (u₀ z)).comp (fderivWithin ℝ N (closedBall 0 1) z Complex.I) +
          ((fderiv ℝ (Jtilde H J₀) (u₀ z)).flip
            (fderivWithin ℝ u₀ (closedBall 0 1) z Complex.I)).comp (N z)) (b z) := by
  set D : Set ℂ := closedBall 0 1 with hD
  set J := Jtilde H J₀ with hJdef
  obtain ⟨⟨-, hu, hu0, hhol, -, -⟩, -⟩ := hu₀
  simp only [Finset.coe_empty, Set.diff_empty] at hu hu0 hhol
  have hBD : ball (0 : ℂ) 1 ⊆ D := ball_subset_closedBall
  obtain ⟨hOo, hJc, hJJ⟩ := (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1
  have hzD : z ∈ D := hBD hz
  have hnD : ∀ w ∈ ball (0 : ℂ) 1, D ∈ 𝓝 w := fun w hw =>
    mem_of_superset (isOpen_ball.mem_nhds hw) hBD
  have hBn : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hud : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ u₀ w := fun w hw =>
    (hu.contDiffAt (hnD w hw)).differentiableAt (by simp)
  have had : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ a w := fun w hw =>
    (has.contDiffAt (hnD w hw)).differentiableAt (by simp)
  have hbd : DifferentiableAt ℝ b z := (hbs.contDiffAt (hnD z hz)).differentiableAt (by simp)
  have hNd : DifferentiableAt ℝ N z := (hN.contDiffAt (hnD z hz)).differentiableAt (by simp)
  have hJd : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ J (u₀ w) := fun w hw =>
    (hJc.contDiffAt (hOo.mem_nhds (hu0 w (hBD hw)))).differentiableAt (by simp)
  have hDuz : ∀ w ∈ ball (0 : ℂ) 1, fderivWithin ℝ u₀ D w = fderiv ℝ u₀ w := fun w hw =>
    fderivWithin_of_mem_nhds (hnD w hw)
  have hdNz : fderivWithin ℝ N D z = fderiv ℝ N z := fderivWithin_of_mem_nhds (hnD z hz)
  set ξ₁ : ℂ → V 1 := fun w => fderiv ℝ u₀ w (a w) with hξ₁
  set ξ₂ : ℂ → V 1 := fun w => N w (b w) with hξ₂
  have hξeq : (fun w => fderivWithin ℝ u₀ D w (a w) + N w (b w)) =ᶠ[𝓝 z] ξ₁ + ξ₂ := by
    filter_upwards [hBn] with w hw
    simp only [Pi.add_apply, hξ₁, hξ₂, hDuz w hw]
  have hgerm : ∀ τ : ℝ,
      JHolomorphic.dbarJ J (u₀ + τ • fun w => fderivWithin ℝ u₀ D w (a w) + N w (b w)) z =
      JHolomorphic.dbarJ J (u₀ + τ • (ξ₁ + ξ₂)) z := by
    intro τ
    have hev : (u₀ + τ • fun w => fderivWithin ℝ u₀ D w (a w) + N w (b w)) =ᶠ[𝓝 z]
        (u₀ + τ • (ξ₁ + ξ₂)) := by
      filter_upwards [hξeq] with w hw
      simp only [Pi.add_apply, Pi.smul_apply] at hw ⊢
      rw [hw]
    unfold JHolomorphic.dbarJ
    rw [hev.fderiv_eq, hev.eq_of_nhds]
  have hfd1 : ContDiffOn ℝ ∞ (fderiv ℝ u₀) (ball 0 1) :=
    (hu.mono hBD).fderiv_of_isOpen isOpen_ball (by simp)
  have hξ₁d : DifferentiableAt ℝ ξ₁ z :=
    ((hfd1.contDiffAt hBn).differentiableAt (by simp)).clm_apply (had z hz)
  have hξ₂h : HasFDerivAt ξ₂ ((N z).comp (fderiv ℝ b z) + (fderiv ℝ N z).flip (b z)) z :=
    HasFDerivAt.clm_apply hNd.hasFDerivAt hbd.hasFDerivAt
  have hL := JHolomorphic.hasDerivAt_dbarJ_add_smul J u₀ (ξ₁ + ξ₂) z (hud z hz)
    (hξ₁d.add hξ₂h.differentiableAt) (hJd z hz)
  have hL1 := JHolomorphic.hasDerivAt_dbarJ_add_smul J u₀ ξ₁ z (hud z hz) hξ₁d (hJd z hz)
  have hC2 := JHolomorphic.hasDerivAt_dbarJ_add_smul_fderiv J (ball 0 1) isOpen_ball u₀
    ((hu.mono hBD).of_le (WithTop.coe_le_coe.2 le_top)) hJd
    (fun w hw => hJJ (u₀ w) (hu0 w (hBD hw))) hhol a had z hz
  have hT := hL1.unique hC2
  rw [show (fun τ : ℝ => JHolomorphic.dbarJ J
      (u₀ + τ • fun w => fderivWithin ℝ u₀ D w (a w) + N w (b w)) z) =
    fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • (ξ₁ + ξ₂)) z from funext hgerm, hL.deriv]
  rw [fderiv_add hξ₁d hξ₂h.differentiableAt, hξ₂h.fderiv]
  simp only [ds, dt, hdNz, hDuz z hz, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.flip_apply,
    Pi.add_apply, map_add, hξ₂]
  rw [map_add] at hT
  rw [hNJ z hzD, ← hT]
  abel

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (z₀ : ℂ) (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiffOn ℝ ∞ N (closedBall 0 1))
    (hNJ : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
        N z (Complex.I * ν) = Jtilde H J₀ (u₀ z) (N z ν))
    (a b : ℂ → ℂ) (has : ContDiffOn ℝ ∞ a (closedBall 0 1))
    (hbs : ContDiffOn ℝ ∞ b (closedBall 0 1)) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀)
        (u₀ + τ • fun w => fderivWithin ℝ u₀ (closedBall 0 1) w (a w) + N w (b w)) z) 0 =
      fderivWithin ℝ u₀ (closedBall 0 1) z (ds a z + Complex.I * dt a z) +
        N z (ds b z + Complex.I * dt b z) +
        (fderivWithin ℝ N (closedBall 0 1) z 1 +
          (Jtilde H J₀ (u₀ z)).comp (fderivWithin ℝ N (closedBall 0 1) z Complex.I) +
          ((fderiv ℝ (Jtilde H J₀) (u₀ z)).flip
            (fderivWithin ℝ u₀ (closedBall 0 1) z Complex.I)).comp (N z)) (b z) :=
  krc_frame_identity H hH e z₀ J₀ hJ₀ u₀ hu₀ N hN hNJ a b has hbs z hz

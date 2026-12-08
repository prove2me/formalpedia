-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalAffineScaleGap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:27:38.56956+00:00
-- url     : https://prove2.me/submissions/60ab70a9-cb4d-4c26-a5a7-6ac64e181a1c

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set
noncomputable section
set_option autoImplicit false

theorem solution (W v : ℝ → ℝ) (c x d e : ℝ)
    (hc : 0 ≤ c) (hcx : c < x) (hd : 0 < d) (hde : d ≤ e)
    (hW0 : ∀ z < 0, W z = 0) (hv0 : ∀ z < 0, v z = 0)
    (hWp : ∀ z ≥ 0, 0 ≤ W z) (hWm : MonotoneOn W (Ici 0))
    (hWc : ContinuousOn W (Icc c x))
    (hDiff : ∀ z ∈ Ioo c x, DifferentiableAt ℝ W z)
    (hD : ∀ z ∈ Ioo c x, deriv W z ≤ e)
    (hV1 : ∀ z ∈ Icc 0 c, v z = W z/d)
    (hV2 : ∀ z ∈ Icc c x, v z = z-c+W c/d) :
    0 ≤ v x-W x/e ∧ ∀ z ≤ x, v z-W z/e ≤ v x-W x/e := by
  let G := fun z : ℝ => z-c+W c/d-W z/e
  let C := (1/d-1/e)
  have he : 0 < e := hd.trans_le hde
  have hC : 0 ≤ C := sub_nonneg.mpr (one_div_le_one_div_of_le hd hde)
  have hGcont : ContinuousOn G (Icc c x) :=
    ((continuous_id.sub continuous_const).add continuous_const).continuousOn.sub
      (hWc.div_const e)
  have hGd (z : ℝ) (hz : z ∈ Ioo c x) :
      HasDerivAt G (1-deriv W z/e) z := by
    exact (((hasDerivAt_id z).sub_const c).add_const (W c/d)).sub
      (((hDiff z hz).hasDerivAt).div_const e)
  have hGm : MonotoneOn G (Icc c x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c x) hGcont ?_ ?_
    · intro z hz
      rw [interior_Icc] at hz
      exact (hGd z hz).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hGd z hz).deriv]
      exact sub_nonneg.mpr ((div_le_iff₀ he).mpr (by simpa using hD z hz))
  have hfactor (z : ℝ) : W z/d-W z/e = C*W z := by
    dsimp [C]
    ring
  have hcM : c ∈ Icc c x := ⟨le_rfl,hcx.le⟩
  have hxM : x ∈ Icc c x := ⟨hcx.le,le_rfl⟩
  have hGc : G c = C*W c := by simpa [G] using hfactor c
  have hGx : G x = v x-W x/e := by rw [hV2 x hxM]
  have h0 : 0 ≤ v x-W x/e := by
    rw [← hGx]
    apply le_trans _ (hGm hcM hxM hcx.le)
    rw [hGc]
    exact mul_nonneg hC (hWp c hc)
  refine ⟨h0,?_⟩
  intro z hz
  by_cases hn : z < 0
  · rw [hv0 z hn,hW0 z hn]
    simpa using h0
  · by_cases hzc : z ≤ c
    · rw [hV1 z ⟨le_of_not_gt hn,hzc⟩,hfactor,← hGx]
      have hp := hGm hcM hxM hcx.le
      rw [hGc] at hp
      exact (mul_le_mul_of_nonneg_left
        (hWm (mem_Ici.mpr (le_of_not_gt hn)) (mem_Ici.mpr hc) hzc) hC).trans hp
    · have hM : z ∈ Icc c x := ⟨le_of_not_ge hzc,hz⟩
      rw [hV2 z hM,← hGx]
      exact hGm hM hxM hz

-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.contDiffPiecewiseFit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:13:26.417813+00:00
-- url     : https://prove2.me/submissions/018bd693-19d8-4ff7-8c76-c212636f88ad

import Theorems.hex_63.hex_42.Thm_Renaud2019_Parisian_Bridges_derivativePiecewise
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise

open Filter Set Renaud2019.Parisian
open scoped Topology
noncomputable section

open scoped Classical in
theorem solution (S : Set ℝ) (hS : UniqueDiffOn ℝ S) (b : ℝ)
    (f g df dg : ℝ → ℝ)
    (hf : ∀ x ∈ S, HasDerivWithinAt f (df x) S x)
    (hg : ∀ x ∈ S, HasDerivWithinAt g (dg x) S x)
    (hval : b ∈ S → f b = g b) (hder : b ∈ S → df b = dg b)
    (hcL : ContinuousOn df S) (hcR : ContinuousOn dg S) :
    ContDiffOn ℝ 1 (fun y => if y ≤ b then f y else g y) S ∧
      (∀ x ∈ S, derivWithin (fun y => if y ≤ b then f y else g y) S x =
        if x ≤ b then df x else dg x) ∧
      (∀ (ddf ddg : ℝ → ℝ),
        (∀ x ∈ S, HasDerivWithinAt df (ddf x) S x) →
        (∀ x ∈ S, HasDerivWithinAt dg (ddg x) S x) →
        (b ∈ S → ddf b = ddg b) →
        ContinuousOn ddf S → ContinuousOn ddg S →
        ContDiffOn ℝ 2 (fun y => if y ≤ b then f y else g y) S) := by
  classical
  have H (u v : ℝ → ℝ) (hu : ContinuousOn u S) (hv : ContinuousOn v S)
      (he : b ∈ S → u b = v b) : ContinuousOn (fun y => if y ≤ b then u y else v y) S := by
    apply ContinuousOn.if _ (hu.mono inter_subset_left) (hv.mono inter_subset_left)
    rintro a ⟨ha,hb⟩
    change a ∈ frontier (Iic b) at hb
    rw [frontier_Iic] at hb
    exact (mem_singleton_iff.mp hb).symm ▸ he (mem_singleton_iff.mp hb ▸ ha)
  let F (y : ℝ) := if y ≤ b then f y else g y
  let D (y : ℝ) := if y ≤ b then df y else dg y
  have hFD : ∀ y ∈ S, HasDerivWithinAt F (D y) S y :=
    Bridges.derivativePiecewise S b f g df dg hf hg hval hder
  have hDf : DifferentiableOn ℝ F S := fun y hy => (hFD y hy).differentiableWithinAt
  have hD (y : ℝ) (hy : y ∈ S) : derivWithin F S y = D y := (hFD y hy).derivWithin (hS y hy)
  refine ⟨(contDiffOn_one_iff_derivWithin hS).2 ⟨hDf,(H df dg hcL hcR hder).congr hD⟩,hD,?_⟩
  intro ddf ddg hdf hdg hdd hdcL hdcR
  have DD := Bridges.derivativePiecewise S b df dg ddf ddg hdf hdg hder hdd
  have hDD (y : ℝ) (hy : y ∈ S) : derivWithin D S y = (if y ≤ b then ddf y else ddg y) :=
    (DD y hy).derivWithin (hS y hy)
  have D1 : ContDiffOn ℝ 1 D S := (contDiffOn_one_iff_derivWithin hS).2
    ⟨fun y hy => (DD y hy).differentiableWithinAt,(H ddf ddg hdcL hdcR hdd).congr hDD⟩
  change ContDiffOn ℝ (1+1) F S
  exact (contDiffOn_succ_iff_derivWithin hS).2 ⟨hDf,by simp,(D1.congr hD)⟩

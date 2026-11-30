-- Prove2me | solution 1 for laplacian_lincomb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:47.103137+00:00
-- url     : https://prove2.me/submissions/204e91e1-a9a4-4fde-ac49-745232926162

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_6a.hex_60.Thm_IsHelmholtzOn_const_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution {f g : ℂ → ℝ} {w : ℂ} (a b : ℝ) (hf : ContDiffAt ℝ 2 f w)
    (hg : ContDiffAt ℝ 2 g w) :
    Laplacian.laplacian (fun x => a * f x + b * g x) w =
      a * Laplacian.laplacian f w + b * Laplacian.laplacian g w := by
  have e : (fun x => a * f x + b * g x) = a • f + b • g := by funext x; simp
  have h := (hf.const_smul a).laplacian_add (hg.const_smul b)
  rw [e]
  change Laplacian.laplacian ((fun y => a • f y) + fun y => b • g y) w = _
  rw [h]
  change Laplacian.laplacian (a • f) w + Laplacian.laplacian (b • g) w = _
  rw [InnerProductSpace.laplacian_smul _ hf, InnerProductSpace.laplacian_smul _ hg]
  simp

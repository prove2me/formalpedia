-- Prove2me | Theorems.hex_00.hex_77.Thm_SYK_CLT_GaussianSYK_syk_log_partition_clt
-- name    : SYK.CLT.GaussianSYK.syk_log_partition_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:44.591139+00:00
-- url     : https://prove2.me/theorems/0077ca16-88b5-5278-9bb9-80ac3be3e2b0
-- title:
--   Gaussian SYK: syk log partition clt
-- statement:
--   `thm:free-energy-clt`: conditional on `hFE`, there is a positive radius with
--   $N^{q/2-1}(\log Z_N-\mathbb E\log Z_N)\Rightarrow\mathcal N(0,\rho_q^2(\beta))$.
--   The joint theorem supplies a common radius for this and the partition CLTs.
--   Both main results exclude `β = 0`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Main.lean#L268-L272
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Main.lean#L268-L272

module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_32.hex_ab.Def_SYK_Main
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT SYK.CLT.GaussianSYK
noncomputable section
attribute [instance] Model.fintype Model.decidableEq Model.nonempty
variable {q : ℕ} (S : Model q)

theorem SYK.CLT.GaussianSYK.syk_log_partition_clt (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧
      ∀ β : ℝ, |β| < βq → β ≠ 0 → LogPartitionCLTAt S hFE.ℓ β := by sorry

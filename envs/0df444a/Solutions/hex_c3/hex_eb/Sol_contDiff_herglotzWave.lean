-- Prove2me | solution 1 for contDiff_herglotzWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:40:37.817129+00:00
-- url     : https://prove2.me/submissions/218056ae-da04-40a7-92b7-ed9134fd3c00

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (a : CircFun) : ContDiff ℝ 2 (herglotzWave k a) := by
  have hexp : ContDiff ℝ 2 (fun x : CircFun => NormedSpace.exp x) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hD : ContDiff ℝ 2 (herglotzDir k a) := by
    unfold herglotzDir
    exact contDiff_const.mul (hexp.comp (herglotzPhase k).contDiff)
  exact ((circCoeff 0).restrictScalars ℝ).contDiff.comp hD

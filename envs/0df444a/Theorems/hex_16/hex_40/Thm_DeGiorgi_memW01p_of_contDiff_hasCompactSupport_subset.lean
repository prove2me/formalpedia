-- Prove2me | Theorems.hex_16.hex_40.Thm_DeGiorgi_memW01p_of_contDiff_hasCompactSupport_subset
-- name    : DeGiorgi.memW01p_of_contDiff_hasCompactSupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:39:50.629427+00:00
-- url     : https://prove2.me/theorems/1640737f-2df0-5888-a559-00e98ff76710
-- title:
--   De Giorgi: mem W01p of cont Diff has Compact Support subset
-- statement:
--   A smooth compactly supported function whose support is contained in an open
--   set belongs to `W₀^{1,p}` on that set.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L543-L574
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L543-L574

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.memW01p_of_contDiff_hasCompactSupport_subset
    {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ Ω) :
    MemW01p p f Ω := by sorry

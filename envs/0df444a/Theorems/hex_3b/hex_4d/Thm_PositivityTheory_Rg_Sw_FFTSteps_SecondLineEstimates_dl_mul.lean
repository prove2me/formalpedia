-- Prove2me | Theorems.hex_3b.hex_4d.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_dl_mul
-- name    : PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.dl_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:16:38.736626+00:00
-- url     : https://prove2.me/theorems/3b4d5483-819e-5579-baae-dfc239617bdb
-- title:
--   Second Line Estimates: dl mul
-- statement:
--   The Second Line Estimates construction uses the dl mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/SecLine.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/SecLine.lean#L26-L32

import Definitions.hex_5e.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineB
import Definitions.hex_ba.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps
open PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.dl_mul {c : ℝ} (hc : 0 < c) (t : ℝ) (b : Matrix (Fin n) (Fin n) ℂ) : |t| * dl c t b * kb b ≤ c / 4 := by sorry

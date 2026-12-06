-- Prove2me | Theorems.hex_45.hex_3c.Thm_GlobalTheory_CompanionTheory_FarSeries_exp_mul_le
-- name    : GlobalTheory.CompanionTheory.FarSeries.exp_mul_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:17:25.558577+00:00
-- url     : https://prove2.me/theorems/453ccb2e-a194-5837-9c82-ff4b405d605b
-- title:
--   Far Series: exp mul le
-- statement:
--   The Far Series construction uses the exp mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinFarEstimate.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinFarEstimate.lean#L11-L33

import Mathlib
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_8e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CosetSumAlongMulEquivSubgroups
import Definitions.hex_c2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFarEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FarSeries
open PositivityTheory.RgEis PositivityTheory.Rg.SwEis Topology

theorem GlobalTheory.CompanionTheory.FarSeries.exp_mul_le {a b x s t L : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (hL : |s - t| ≤ L) :
    Real.exp (x * s) ≤ Real.exp ((|a| + |b|) * L) * (Real.exp (a * t) + Real.exp (b * t)) := by sorry

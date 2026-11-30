-- Prove2me | Theorems.hex_30.hex_2c.Thm_GlobalTheory_CompanionTheory_RgEisDGood_gauss_bound
-- name    : GlobalTheory.CompanionTheory.RgEisDGood.gauss_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:01:23.463613+00:00
-- url     : https://prove2.me/theorems/302c2349-f0a6-551e-a634-ed42809f476e
-- title:
--   Rg Eis DGood: gauss bound
-- statement:
--   The Rg Eis DGood construction uses the gauss bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalTermGood.lean#L7-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalTermGood.lean#L7-L79

import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_7e.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTermGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisDGood
open PositivityTheory.RgEis PositivityTheory.RgEis.MG

theorem GlobalTheory.CompanionTheory.RgEisDGood.gauss_bound (b c : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, b ≤ z.re → z.re ≤ c →
    ‖Complex.exp (z ^ 2)‖ * (1 + ‖z‖) ^ 3 ≤ M := by sorry

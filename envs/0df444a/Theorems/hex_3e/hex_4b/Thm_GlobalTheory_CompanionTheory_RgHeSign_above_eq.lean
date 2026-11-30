-- Prove2me | Theorems.hex_3e.hex_4b.Thm_GlobalTheory_CompanionTheory_RgHeSign_above_eq
-- name    : GlobalTheory.CompanionTheory.RgHeSign.above_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:32:37.611008+00:00
-- url     : https://prove2.me/theorems/3e4b2788-6eec-59dc-bd9e-0f91e6f50cc7
-- title:
--   Rg He Sign: above eq
-- statement:
--   The Rg He Sign construction uses the above eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionCoefficientSigns.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionCoefficientSigns.lean#L31-L35

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_a8.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionCoefficientSigns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeSign

theorem GlobalTheory.CompanionTheory.RgHeSign.above_eq {m : ℕ} (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ) (r : ℝ) :
    above d d' r = (univ.filter fun k => r < d k).card + (univ.filter fun j => r < d' j).card := by sorry

-- Prove2me | Theorems.hex_14.hex_51.Thm_GlobalTheory_CompanionTheory_RgHeFrame_pfOrth
-- name    : GlobalTheory.CompanionTheory.RgHeFrame.pfOrth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:55:19.087523+00:00
-- url     : https://prove2.me/theorems/14513def-66e5-5747-ade0-9d61e2ec459d
-- title:
--   Rg He Frame: pf Orth
-- statement:
--   The Rg He Frame construction uses the pf Orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionOffDiagonalIdentity.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionOffDiagonalIdentity.lean#L10-L31

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_0c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionDiagonalIdentityStatement
import Definitions.hex_c8.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionOffDiagonalIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeFrame

theorem GlobalTheory.CompanionTheory.RgHeFrame.pfOrth : ∀ {m : ℕ} (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ),
    Function.Injective (Sum.elim d d') → ∀ i k, i ≠ k →
      1 - ∑ j, pfR d d' j / ((d i - d' j) * (d k - d' j)) = 0 := by sorry

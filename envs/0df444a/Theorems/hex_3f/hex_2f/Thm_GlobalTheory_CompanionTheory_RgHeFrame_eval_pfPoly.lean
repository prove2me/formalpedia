-- Prove2me | Theorems.hex_3f.hex_2f.Thm_GlobalTheory_CompanionTheory_RgHeFrame_eval_pfPoly
-- name    : GlobalTheory.CompanionTheory.RgHeFrame.eval_pfPoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:50:16.624571+00:00
-- url     : https://prove2.me/theorems/3f2f7a98-6630-5782-8b10-c2f5225ab2ea
-- title:
--   Rg He Frame: eval pf Poly
-- statement:
--   The Rg He Frame construction uses the eval pf Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionSquareIdentity.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionSquareIdentity.lean#L16-L27

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_0c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionDiagonalIdentityStatement
import Definitions.hex_cf.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionSquareIdentity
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
open Polynomial
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.RgHeFrame.eval_pfPoly (x : ℝ) (r d' : Fin m → ℝ) (s : ℝ) (hs : ∀ j, s - d' j ≠ 0) :
    (pfPoly x r d').eval s =
      (∏ j, (s - d' j)) * (s - x + ∑ j, r j / (s - d' j)) := by sorry

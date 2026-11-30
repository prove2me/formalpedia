-- Prove2me | Theorems.hex_45.hex_dc.Thm_GlobalTheory_CompanionTheory_RealCount_SpinRel_quad_c
-- name    : GlobalTheory.CompanionTheory.RealCount.SpinRel.quad_c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:03:43.291189+00:00
-- url     : https://prove2.me/theorems/45dcb1ae-5dbd-501d-a42c-8f42279e54bb
-- title:
--   Spin Rel: quad c
-- statement:
--   The Spin Rel construction uses the quad c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinGlRelationsAdjoint.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinGlRelationsAdjoint.lean#L32-L42

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_45.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.SpinRel
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RealCount.SpinRel.quad_c {c : Fin n → Fin n → Matrix ι ι ℂ} (hc : IsCliff c) (a b d g : Fin n) :
    quadM c a b * c d g - c d g * quadM c a b =
      (if b = d then c a g else 0) - (if a = g then c d b else 0) := by sorry

-- Prove2me | Theorems.hex_46.hex_0c.Thm_GlobalTheory_CompanionTheory_LinRec_aeval_shift
-- name    : GlobalTheory.CompanionTheory.LinRec.aeval_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:21:36.43061+00:00
-- url     : https://prove2.me/theorems/460c9511-795b-5192-9a6f-62f2831d4b4d
-- title:
--   Lin Rec: aeval shift
-- statement:
--   The Lin Rec construction uses the aeval shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundOfNatDegree.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundOfNatDegree.lean#L22-L26

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_f3.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundOfNatDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRec

theorem GlobalTheory.CompanionTheory.LinRec.aeval_shift (p : ℂ[X]) (u : ℕ → ℂ) (i : ℕ) :
    aeval shift p u i = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * u (i + j) := by sorry

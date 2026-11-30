-- Prove2me | Theorems.hex_0d.hex_8a.Thm_GlobalTheory_CompanionTheory_LocVan_secondCountable_GL
-- name    : GlobalTheory.CompanionTheory.LocVan.secondCountable_GL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:40:59.08991+00:00
-- url     : https://prove2.me/theorems/0d8a349e-d322-5c22-9fd2-728a1401cf43
-- title:
--   Loc Van: second Countable GL
-- statement:
--   The Loc Van construction uses the second Countable GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableNilrad.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableNilrad.lean#L18-L23

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.secondCountable_GL (n : ℕ) : SecondCountableTopology (GL (Fin n) ℂ) := by sorry

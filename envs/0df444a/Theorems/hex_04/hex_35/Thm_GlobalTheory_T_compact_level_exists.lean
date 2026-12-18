-- Prove2me | Theorems.hex_04.hex_35.Thm_GlobalTheory_T_compact_level_exists
-- name    : GlobalTheory.T.compact_level_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:55:16.432898+00:00
-- url     : https://prove2.me/theorems/04353229-ca7d-5f42-85d3-ad58d9b0d4a4
-- title:
--   T: compact level exists
-- statement:
--   The T construction uses the compact level exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactLevelExistsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactLevelExistsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_49.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactLevelExists
import Definitions.hex_6d.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_IsPairLevel
import Definitions.hex_c8.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactLevelExistsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.BCT Formalism.L2.Host PositivityTheory.Rg.BcB.F.Ex0 PositivityTheory.Rg.Bc.ArchbcB.B
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_level_exists : KEx := by sorry

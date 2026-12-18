-- Prove2me | Theorems.hex_2b.hex_27.Thm_GlobalTheory_T_theta_total_of_hecke_eta
-- name    : GlobalTheory.T.theta_total_of_hecke_eta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:49:21.548645+00:00
-- url     : https://prove2.me/theorems/2b27013a-f27b-57d8-a2ab-868c10ae9ce0
-- title:
--   T: theta total of hecke eta
-- statement:
--   The T construction uses the theta total of hecke eta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTotalOfHeckeEtaStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTotalOfHeckeEtaStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTotalOfHeckeEta
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_0b.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTotalOfHeckeEtaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_total_of_hecke_eta : HeckeEta → ThTotal := by sorry

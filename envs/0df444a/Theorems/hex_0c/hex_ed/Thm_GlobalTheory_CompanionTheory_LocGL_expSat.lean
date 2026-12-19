-- Prove2me | Theorems.hex_0c.hex_ed.Thm_GlobalTheory_CompanionTheory_LocGL_expSat
-- name    : GlobalTheory.CompanionTheory.LocGL.expSat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:04:05.633366+00:00
-- url     : https://prove2.me/theorems/0cedd0d3-6904-5585-8ca2-f3bfa37e923f
-- title:
--   Loc GL: exp Sat
-- statement:
--   The Loc GL construction uses the exp Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExpSat.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExpSat.lean#L11-L22

import Mathlib
import Definitions.hex_6b.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SocleOne
import Definitions.hex_38.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSocleProdIrrCongr
import Definitions.hex_97.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LOneSatakeBoundStatement
import Definitions.hex_b6.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddingOfExponent
import Definitions.hex_10.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpSat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGL

theorem GlobalTheory.CompanionTheory.LocGL.expSat : PositivityTheory.SphericalProduct.ExpSat := by sorry

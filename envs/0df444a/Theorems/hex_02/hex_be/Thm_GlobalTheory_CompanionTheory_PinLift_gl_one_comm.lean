-- Prove2me | Theorems.hex_02.hex_be.Thm_GlobalTheory_CompanionTheory_PinLift_gl_one_comm
-- name    : GlobalTheory.CompanionTheory.PinLift.gl_one_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:25:26.455134+00:00
-- url     : https://prove2.me/theorems/02be0782-6a3f-5cdd-818b-4ab56b00fc69
-- title:
--   Pin Lift: gl one comm
-- statement:
--   The Pin Lift construction uses the gl one comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportOfExponentOfCasselman.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportOfExponentOfCasselman.lean#L15-L23

import Mathlib
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_72.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedEigenvectorExistsStatement
import Definitions.hex_31.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetCuspidalSupportOfFunctionalStatement
import Definitions.hex_59.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusReciprocityNonzero
import Definitions.hex_5a.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleAdmissibleFixedStatement
import Definitions.hex_74.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorFixedDeepLevelStatement
import Definitions.hex_7e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepLevelSubgroupsFiltrationStatement
import Definitions.hex_ba.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportOfExponentOfCasselman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PinLift

theorem GlobalTheory.CompanionTheory.PinLift.gl_one_comm {k : Type} [Field k] (a b : GL (Fin 1) k) : a * b = b * a := by sorry

-- Prove2me | Theorems.hex_07.hex_04.Thm_GlobalTheory_CompanionTheory_TwUnfold_unfold2_of
-- name    : GlobalTheory.CompanionTheory.TwUnfold.unfold2_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T17:43:17.18594+00:00
-- url     : https://prove2.me/theorems/07047f0c-3909-5914-9be3-ad53095cf891
-- title:
--   Tw Unfold: unfold2 of
-- statement:
--   The Tw Unfold construction uses the unfold2 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiscreteTopologyProdMap.lean#L102-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiscreteTopologyProdMap.lean#L102-L176

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiscreteTopologyProdMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Function
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold

theorem GlobalTheory.CompanionTheory.TwUnfold.unfold2_of (hM : Mahler) : Unfold2 := by sorry

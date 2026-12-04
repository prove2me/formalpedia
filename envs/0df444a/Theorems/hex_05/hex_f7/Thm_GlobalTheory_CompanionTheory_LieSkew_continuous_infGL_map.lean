-- Prove2me | Theorems.hex_05.hex_f7.Thm_GlobalTheory_CompanionTheory_LieSkew_continuous_infGL_map
-- name    : GlobalTheory.CompanionTheory.LieSkew.continuous_infGL_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:55:50.745789+00:00
-- url     : https://prove2.me/theorems/05f7d34d-e081-5c08-b29e-1d0c3a57083f
-- title:
--   Lie Skew: continuous inf GL map
-- statement:
--   The Lie Skew construction uses the continuous inf GL map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieSkewAdjointL2.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieSkewAdjointL2.lean#L10-L16

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_0e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExistsStatement
import Definitions.hex_90.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerDerivativeTranslateStatement
import Definitions.hex_de.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LieSkew

theorem GlobalTheory.CompanionTheory.LieSkew.continuous_infGL_map (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) :
    Continuous (infGL E a) := by sorry

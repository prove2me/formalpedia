-- Prove2me | Theorems.hex_14.hex_2a.Thm_GlobalTheory_CompanionTheory_QuotVan_absVanish_of
-- name    : GlobalTheory.CompanionTheory.QuotVan.absVanish_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:08:39.281389+00:00
-- url     : https://prove2.me/theorems/142aa768-cb03-598e-9229-8ff4174a564a
-- title:
--   Quot Van: abs Vanish of
-- statement:
--   The Quot Van construction uses the abs Vanish of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralEqSmulIntegralAvg.lean#L150-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralEqSmulIntegralAvg.lean#L150-L203

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_2a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarQK
import Definitions.hex_05.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapWithDensityEqOfScale
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_a1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqSmulIntegralAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan

theorem GlobalTheory.CompanionTheory.QuotVan.absVanish_of (hQK : HaarQK) (hNM : HaarNM) : AbsVanish := by sorry

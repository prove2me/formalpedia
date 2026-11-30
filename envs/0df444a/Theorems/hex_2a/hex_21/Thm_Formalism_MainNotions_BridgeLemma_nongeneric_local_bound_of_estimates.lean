-- Prove2me | Theorems.hex_2a.hex_21.Thm_Formalism_MainNotions_BridgeLemma_nongeneric_local_bound_of_estimates
-- name    : Formalism.MainNotions.BridgeLemma.nongeneric_local_bound_of_estimates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:10:43.514695+00:00
-- url     : https://prove2.me/theorems/2a21ae03-a7b8-5e9e-9e5a-da483fd08365
-- title:
--   Bridge Lemma: nongeneric local bound of estimates
-- statement:
--   The Bridge Lemma construction uses the nongeneric local bound of estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L1302-L1308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L1302-L1308

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel

theorem Formalism.MainNotions.BridgeLemma.nongeneric_local_bound_of_estimates (k r c : ℕ) (C₀ C : ℝ) (hC1 : (gainBoundConstant c C₀ : ℝ) ≤ C) (hC2 : (nongenericConstantNoGain c : ℝ) ≤ C)
    (h : NGStepsAll k r c C₀) : NonGenericAndKTwoTheorems.NonGenericLocalBound k r C := by sorry

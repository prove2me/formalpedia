-- Prove2me | Theorems.hex_07.hex_57.Thm_GlobalTheory_RowShape_primAt_rowJac
-- name    : GlobalTheory.RowShape.primAt_rowJac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:37.229482+00:00
-- url     : https://prove2.me/theorems/0757a809-84b8-5b8f-b036-eef58e0ca535
-- title:
--   Row Shape: prim At row Jac
-- statement:
--   The Row Shape construction uses the prim At row Jac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiFlagCharPrimitiveMovedLatticeLargeDepth.lean#L66-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiFlagCharPrimitiveMovedLatticeLargeDepth.lean#L66-L86

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_62.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TiltSc
import Definitions.hex_71.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdVLeOfLoc
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiPrimitiveStandardFramesFourierJacobiLevel
import Definitions.hex_02.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulFractionalIdealCompletionSubsetIffMemQuotient
import Definitions.hex_fc.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentCompletionIffCharacterDual
import Definitions.hex_e9.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiFlagCharPrimitiveMovedLatticeLargeDepth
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RowShape
open PrimJac

theorem GlobalTheory.RowShape.primAt_rowJac {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (ψ : AddChar (AF D.host.F) ℂ)
    (hψ : IsStdChar D ψ (-1)) (n : ℕ) (hn : n < D.R.m) (σ : ℕ) (h : D.R.m - 1 - n = 2 * σ) (v : Pl D) :
    PrimAt ψ (rowJac G n hn σ h) (rowN G n) v := by sorry

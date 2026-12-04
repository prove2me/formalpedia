-- Prove2me | Theorems.hex_20.hex_1a.Thm_GlobalTheory_CompanionTheory_CFin_exists_nat_mul_isIntegral
-- name    : GlobalTheory.CompanionTheory.CFin.exists_nat_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:19:46.942519+00:00
-- url     : https://prove2.me/theorems/201abfc9-cb53-5ae1-a2eb-f59fd330e417
-- title:
--   CFin: exists nat mul is Integral
-- statement:
--   The CFin construction uses the exists nat mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactFiniteRationalDenominator.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactFiniteRationalDenominator.lean#L15-L17

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_d5.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSide
import Definitions.hex_d4.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFiniteRationalDenominator
import Theorems.hex_cc.hex_c7.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__exists_nat_mul_isIntegral_373366b61ebd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin

theorem GlobalTheory.CompanionTheory.CFin.exists_nat_mul_isIntegral {E : Type} [Field E] [NumberField E] (x : E) :
    ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : E) * x) := by sorry

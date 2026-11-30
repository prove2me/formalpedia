-- Prove2me | Theorems.hex_2c.hex_2c.Thm_P2M_GlobalTheory_SepReal_DerInt_norm_exp_sub_one_le__9741850e84d0
-- name    : P2M_GlobalTheory_SepReal_DerInt_norm_exp_sub_one_le__9741850e84d0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:14:26.445931+00:00
-- url     : https://prove2.me/theorems/2c2c2eac-2dab-5b05-b8f1-3b44c66e67d6
-- title:
--   P2 M Global Theory Sep Real Der Int norm exp sub one le  9741850e84d0: P2 M Global Theory Sep Real Der Int norm exp sub one le  9741850e84d0
-- statement:
--   The P2 M Global Theory Sep Real Der Int norm exp sub one le  9741850e84d0 construction uses the P2 M Global Theory Sep Real Der Int norm exp sub one le  9741850e84d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslateCoefficientDerivativeIntegralBoundsOfLa.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslateCoefficientDerivativeIntegralBoundsOfLa.lean#L74-L83

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientDerivativeIntegralBoundsOfLa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.DerInt

theorem P2M_GlobalTheory_SepReal_DerInt_norm_exp_sub_one_le__9741850e84d0 {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (x : A) :
    ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by sorry

alias «GlobalTheory».«SepReal».«DerInt».«norm_exp_sub_one_le'» := P2M_GlobalTheory_SepReal_DerInt_norm_exp_sub_one_le__9741850e84d0

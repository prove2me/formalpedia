-- Prove2me | Theorems.hex_14.hex_2d.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_PfCont_mul_concat_column
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.PfCont.mul_concat_column
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:49:53.461549+00:00
-- url     : https://prove2.me/theorems/142de424-8a1f-547a-abf7-58edf0ec1096
-- title:
--   Pf Cont: mul concat column
-- statement:
--   The Pf Cont construction uses the mul concat column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRightPartialFourier.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRightPartialFourier.lean#L11-L15

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_08.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHolomorphyInParameter
import Definitions.hex_ea.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRightPartialFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.PfCont

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.PfCont.mul_concat_column {F : Type} [Field F] (u A : Matrix (Fin 2) (Fin 2) F) (y : Fin 2 → F) :
    u * cat3 A y = cat3 (u * A) (u *ᵥ y) := by sorry

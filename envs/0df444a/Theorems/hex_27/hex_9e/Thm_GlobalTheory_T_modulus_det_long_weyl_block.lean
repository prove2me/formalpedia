-- Prove2me | Theorems.hex_27.hex_9e.Thm_GlobalTheory_T_modulus_det_long_weyl_block
-- name    : GlobalTheory.T.modulus_det_long_weyl_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:50.815702+00:00
-- url     : https://prove2.me/theorems/279ea3f9-4c35-59ad-905a-52a777d90d31
-- title:
--   T: modulus det long weyl block
-- statement:
--   The T construction uses the modulus det long weyl block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusDetLongWeylBlockStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusDetLongWeylBlockStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusDetLongWeylBlock
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_dd.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusDetLongWeylBlockStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modulus_det_long_weyl_block : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (h : GL (Fin 2) F), mp (GeneralLinearGroup.det (w3 * tinv (em h))) 1 = mp (GeneralLinearGroup.det h) (-1) := by sorry

-- Prove2me | Theorems.hex_0d.hex_70.Thm_GlobalTheory_CompanionTheory_InnerIntegralLongWeyl_block_long_weyl3_diag_concatenation
-- name    : GlobalTheory.CompanionTheory.InnerIntegralLongWeyl.block_long_weyl3_diag_concatenation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:19.133483+00:00
-- url     : https://prove2.me/theorems/0d707c96-d5c2-5020-930a-9d7a7317530a
-- title:
--   Inner Integral Long Weyl: block long weyl3 diag concatenation
-- statement:
--   The Inner Integral Long Weyl construction uses the block long weyl3 diag concatenation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralEqLeftPartialFourier.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralEqLeftPartialFourier.lean#L32-L43

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_b0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralEqLeftPartialFourier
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InnerIntegralLongWeyl
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.InnerIntegralLongWeyl.block_long_weyl3_diag_concatenation (x : Fin 2 → F) (h : GL (Fin 2) F) :
    LFS.blk x * (w3 * tinv (em h) : GL (Fin 3) F).val = cat3 (col2 x * (tinv h).val) e1 := by sorry

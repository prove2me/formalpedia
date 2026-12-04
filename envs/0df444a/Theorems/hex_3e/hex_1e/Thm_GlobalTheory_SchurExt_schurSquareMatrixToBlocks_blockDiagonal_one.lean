-- Prove2me | Theorems.hex_3e.hex_1e.Thm_GlobalTheory_SchurExt_schurSquareMatrixToBlocks_blockDiagonal_one
-- name    : GlobalTheory.SchurExt.schurSquareMatrixToBlocks_blockDiagonal_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:31:38.464364+00:00
-- url     : https://prove2.me/theorems/3e1e7794-a4cd-5a2a-ac32-9edf4e3ebb80
-- title:
--   Schur Ext: schur Square Matrix To Blocks block Diagonal one
-- statement:
--   The Schur Ext construction uses the schur Square Matrix To Blocks block Diagonal one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurComplementExtensionFunctionBlockDiagApply.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurComplementExtensionFunctionBlockDiagApply.lean#L8-L18

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ee.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementExtensionFunctionBlockDiagApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SchurExt

theorem GlobalTheory.SchurExt.schurSquareMatrixToBlocks_blockDiagonal_one {R : Type} [CommRing R] (m r : ℕ) (h : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    blk (GroundTheory.Automorphic.FourierWhittaker.blockMat (by omega : m + 1 ≤ m + r + 1 + 1) h) =
      Matrix.fromBlocks h 0 0 1 := by sorry

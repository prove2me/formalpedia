-- Prove2me | Theorems.hex_0c.hex_02.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_isUnit_det_of_res
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.isUnit_det_of_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:19.747721+00:00
-- url     : https://prove2.me/theorems/0c024901-5148-5d44-b612-3136deb1c76c
-- title:
--   Hgt: is Unit det of res
-- statement:
--   The Hgt construction uses the is Unit det of res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L104-L108

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem GlobalTheory.CompanionTheory.Jp.Hgt.isUnit_det_of_res {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι O)
    (G : GL ι (IsLocalRing.ResidueField O)) (h : X.map (IsLocalRing.residue O) = G.1) : IsUnit X.det := by sorry

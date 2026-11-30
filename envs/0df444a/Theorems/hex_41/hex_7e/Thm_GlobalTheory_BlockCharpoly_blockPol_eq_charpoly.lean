-- Prove2me | Theorems.hex_41.hex_7e.Thm_GlobalTheory_BlockCharpoly_blockPol_eq_charpoly
-- name    : GlobalTheory.BlockCharpoly.blockPol_eq_charpoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:14:58.264493+00:00
-- url     : https://prove2.me/theorems/417e61f9-2412-50f0-897c-b411c977ca96
-- title:
--   Block Charpoly: block Pol eq charpoly
-- statement:
--   The Block Charpoly construction uses the block Pol eq charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentBlockCharPolyEqCharpolyImage.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentBlockCharPolyEqCharpolyImage.lean#L66-L73

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_6d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockCharPolyEqCharpolyImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
open GlobalTheory GlobalTheory.BlockCharpoly
open Polynomial

theorem GlobalTheory.BlockCharpoly.blockPol_eq_charpoly {K : Type} [Field K] {n t : ℕ} (e : Matrix (Fin n) (Fin n) K)
    (he : e * e = e) (hr : e.rank = t) :
    ∃ (a : Matrix (Fin n) (Fin t) K) (b : Matrix (Fin t) (Fin n) K), b * a = 1 ∧ a * b = e ∧
      ∀ M : Matrix (Fin n) (Fin n) K, blockPol e (e * M * e) = (b * M * a).charpoly := by sorry

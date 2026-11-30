-- Prove2me | Theorems.hex_25.hex_16.Thm_GlobalTheory_CompanionTheory_LeibPhi_IotaProj_blockIndex_succ_false
-- name    : GlobalTheory.CompanionTheory.LeibPhi.IotaProj.blockIndex_succ_false
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:32:42.199671+00:00
-- url     : https://prove2.me/theorems/2516c150-2ea3-5615-b2a1-fce5e8abce98
-- title:
--   Iota Proj: block Index succ false
-- statement:
--   The Iota Proj construction uses the block Index succ false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicProjEmbeddingCompat.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicProjEmbeddingCompat.lean#L10-L15

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_55.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi GlobalTheory.CompanionTheory.LeibPhi.IotaProj

theorem GlobalTheory.CompanionTheory.LeibPhi.IotaProj.blockIndex_succ_false (m j : ℕ) (a : Fin m) :
    eGP m (j + 1) ⟨false, a⟩ = (Fin.castSucc (eGP m j ⟨false, a⟩) : Fin (m + j + 1 + 1)) := by sorry

-- Prove2me | Theorems.hex_08.hex_9b.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_isIrreducible_ind__segTerm_4b8fecd80bcf
-- name    : P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_isIrreducible_ind__segTerm_4b8fecd80bcf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:42:59.625581+00:00
-- url     : https://prove2.me/theorems/089b17cd-be6d-5295-9def-ab043e36e199
-- title:
--   P2 M Global Theory Companion Theory BZShell Swap Pair is Irreducible ind  seg Term 4b8fecd80bcf: P2 M Global Theory Companion Theory BZShell Swap Pair is Irreducible ind  seg Term 4b8fecd80bcf
-- statement:
--   The P2 M Global Theory Companion Theory BZShell Swap Pair is Irreducible ind  seg Term 4b8fecd80bcf construction uses the P2 M Global Theory Companion Theory BZShell Swap Pair is Irreducible ind  seg Term 4b8fecd80bcf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L86-L94

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_isIrreducible_ind__segTerm_4b8fecd80bcf {a N : ℕ} (π : Representation ℂ (GL (Fin a) k) V) (hN : 2 * a = N) (h : a + a = N)
    (hirr : (multiProd (GlobalTheory.Published.consecBlocks 2 a) (segTerm π 2)).IsIrreducible) :
    (ind₂ (stdSum h) (extTensor (segTerm π 2 0) (segTerm π 2 1))).IsIrreducible := by sorry

alias «GlobalTheory».«CompanionTheory».«BZShell».«SwapPair».«isIrreducible_ind₂_segTerm» := P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_isIrreducible_ind__segTerm_4b8fecd80bcf

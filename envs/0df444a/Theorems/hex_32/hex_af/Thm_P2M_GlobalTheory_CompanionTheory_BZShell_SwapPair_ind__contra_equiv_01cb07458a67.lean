-- Prove2me | Theorems.hex_32.hex_af.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_equiv_01cb07458a67
-- name    : P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_equiv_01cb07458a67
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:39:35.524438+00:00
-- url     : https://prove2.me/theorems/32af5f41-ac4d-52b5-8865-54d9d10aa52b
-- title:
--   P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra equiv 01cb07458a67: P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra equiv 01cb07458a67
-- statement:
--   The P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra equiv 01cb07458a67 construction uses the P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra equiv 01cb07458a67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L64-L70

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

theorem P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_equiv_01cb07458a67 {r t N : ℕ} (π₁ : Representation ℂ (GL (Fin r) k) V)
    (π₂ : Representation ℂ (GL (Fin t) k) W)
    (hs₁ : IsSmooth π₁) (hi₁ : π₁.IsIrreducible) (hs₂ : IsSmooth π₂) (hi₂ : π₂.IsIrreducible) (h : r + t = N) :
    Nonempty ((ind₂ (stdSum h) (extTensor (contra π₁) (contra π₂))).Equiv
      (contra (ind₂ (stdSum h) (extTensor π₁ π₂)))) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZShell».«SwapPair».«ind₂_contra_equiv» := P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_equiv_01cb07458a67

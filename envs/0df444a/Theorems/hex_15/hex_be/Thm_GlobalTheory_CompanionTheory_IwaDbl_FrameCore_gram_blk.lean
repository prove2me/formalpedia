-- Prove2me | Theorems.hex_15.hex_be.Thm_GlobalTheory_CompanionTheory_IwaDbl_FrameCore_gram_blk
-- name    : GlobalTheory.CompanionTheory.IwaDbl.FrameCore.gram_blk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T00:20:33.271476+00:00
-- url     : https://prove2.me/theorems/15be65b2-4cf0-5198-bd66-62d9691bbb1a
-- title:
--   Frame Core: gram blk
-- statement:
--   The Frame Core construction uses the gram blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/HasIwasawaOfFrame.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/HasIwasawaOfFrame.lean#L120-L126

import Mathlib
import Definitions.hex_9e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocGram
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_07.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_CharacterAugmentationSubspaceQuotientActionTop
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsBasisCols
import Definitions.hex_e9.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasIwasawaOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.CompanionTheory.IwaDbl.FrameCore
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwaDbl.FrameCore.gram_blk (σ : E →ₐ[F] E) {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
    (hQ : Q = dblGram finSumFinEquiv J) (b : GL (Fin n) (R ⊗[F] E)) :
    cT (sigR R σ) (blkGL finSumFinEquiv (b, b)).1 * JR R Q * (blkGL finSumFinEquiv (b, b)).1 =
      dblGram finSumFinEquiv (locGram σ J b) := by sorry

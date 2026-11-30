-- Prove2me | Theorems.hex_28.hex_18.Thm_GlobalTheory_BlockDecompositionExistence_eig_ne_bot
-- name    : GlobalTheory.BlockDecompositionExistence.eig_ne_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:13.082015+00:00
-- url     : https://prove2.me/theorems/2818fc40-8a47-5f8d-bafc-907d794aac47
-- title:
--   Block Decomposition Existence: eig ne bot
-- statement:
--   The Block Decomposition Existence construction uses the eig ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeOne.lean#L115-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeOne.lean#L115-L150

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColumnCharacterEigenSubmoduleNeBotStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBotStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePredStatement
import Definitions.hex_61.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOneStatement
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCommonFixedLeOneOfCommutingHeckeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOneStatement
import Definitions.hex_66.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockDecompositionExistence
open GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.BlockDecompositionExistence.eig_ne_bot [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) (hσ : IsCuspDatum b σ) :
    eig σ {p : blockTri (κ := F) b | (p : GL (Fin r) F) ∈ unip F r} (fun p => ψ (edgeSum (blkEdge b) (p : GL (Fin r) F))) ≠ ⊥ := by sorry

-- Prove2me | Theorems.hex_32.hex_8c.Thm_GlobalTheory_PDiv_frobKerIdeal_le_kerIdeal_relFrob
-- name    : GlobalTheory.PDiv.frobKerIdeal_le_kerIdeal_relFrob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:25:21.838975+00:00
-- url     : https://prove2.me/theorems/328c5bd9-8f29-503d-814a-d64ab0c85d43
-- title:
--   PDiv: frob Ker Ideal le ker Ideal rel Frob
-- statement:
--   The PDiv construction uses the frob Ker Ideal le ker Ideal rel Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusKernelIdealEqKernelRelativeFrobenius.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusKernelIdealEqKernelRelativeFrobenius.lean#L15-L26

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFrobeniusKernelIdealLeFrobeniusKernelIde
import Definitions.hex_b5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelIdealEqKernelRelativeFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDiv

theorem GlobalTheory.PDiv.frobKerIdeal_le_kerIdeal_relFrob (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (h : (p : R) = 0) (G : PDivGroup p R) (n : ℕ) :
    frobKerIdeal p R (G.A n) ≤ kerIdeal ((relFrob h G).app n) := by sorry

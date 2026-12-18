-- Prove2me | solution 1 for GlobalTheory.T.relativeFrobeniusKernelIdeal_le_frobeniusKernelIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:43:52.775279+00:00
-- url     : https://prove2.me/submissions/83f7d394-7474-4d4f-9b06-ea9cf92f1f84

import Mathlib
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFrobeniusKernelIdealLeFrobeniusKernelIde
import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFrobeniusKernelIdealLeFrobeniusKernelIdeStatement
import Theorems.hex_dd.hex_05.Thm_GlobalTheory_PDiv_kerIdeal_relFrob_le_frobKerIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R) (n : ℕ), kerIdeal ((relFrob h G).app n) ≤ frobKerIdeal p R (G.A n) := by
  first | exact @GlobalTheory.PDiv.kerIdeal_relFrob_le_frobKerIdeal | exact GlobalTheory.PDiv.kerIdeal_relFrob_le_frobKerIdeal | (intros; apply GlobalTheory.PDiv.kerIdeal_relFrob_le_frobKerIdeal <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors.blockEmb_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:05:51.299104+00:00
-- url     : https://prove2.me/submissions/b13a324a-c536-4852-975a-4ac0ca921120

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors
open Formalism.L2.DIV GlobalTheory.FinGL
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors
theorem _root_.solution (b : Fin r → ℕ) (c : ℕ) {d : ℕ} (h : Fintype.card (Block b c) = d) (g : GL (Fin d) F)
    (i j : Fin r) (hij : ¬ (b i = c ∧ b j = c)) :
    ((blockEmb b c h g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j = (1 : Matrix (Fin r) (Fin r) F) i j :=
  blockMat_out b c _ i j hij
end GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors

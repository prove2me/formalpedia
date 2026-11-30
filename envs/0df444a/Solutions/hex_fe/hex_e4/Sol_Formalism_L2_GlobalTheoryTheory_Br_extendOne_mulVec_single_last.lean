-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.extendOne_mulVec_single_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:22:56.245878+00:00
-- url     : https://prove2.me/submissions/267c5bc2-8cf3-46d8-89e6-92377021041a

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (g : Matrix (Fin n) (Fin n) R) : blk1 g *ᵥ Pi.single (Fin.last n) 1 = Pi.single (Fin.last n) 1 := by
  ext i
  rw [Matrix.mulVec_single_one]
  induction i using Fin.lastCases with
  | last => simp [blk1]
  | cast i => simp [blk1, Fin.castSucc_ne_last]
end Formalism.L2.GlobalTheoryTheory.Br

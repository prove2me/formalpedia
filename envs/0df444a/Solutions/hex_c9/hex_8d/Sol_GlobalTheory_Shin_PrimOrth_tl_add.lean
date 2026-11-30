-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.tl_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:39:40.570584+00:00
-- url     : https://prove2.me/submissions/85e7610b-651e-4c30-836f-e89697c7cf6d

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Theorems.hex_a3.hex_bb.Thm_GlobalTheory_Shin_PrimOrth_entry_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.PrimOrth
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.PrimOrth
theorem _root_.solution {a n : ℕ} (M H : Matrix (Fin n) (Fin n) F)
    (hH : Matrix.toLin' H ∈ nilRad (headSub a n)) : tl a (M + H) = tl a M := by
  ext i j
  simp only [tl, ent]
  split_ifs with h
  · rw [Matrix.add_apply, entry_eq_zero H hH _ _ (Or.inr j.2), add_zero]
  · rfl
end GlobalTheory.Shin.PrimOrth

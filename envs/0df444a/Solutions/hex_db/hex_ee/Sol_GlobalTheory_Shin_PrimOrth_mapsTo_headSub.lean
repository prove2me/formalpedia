-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.mapsTo_headSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:00:42.330801+00:00
-- url     : https://prove2.me/submissions/3dfbc53b-112d-4a24-a495-1f0ff7643d11

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Theorems.hex_cb.hex_b5.Thm_GlobalTheory_Shin_PrimOrth_mem_headSub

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
theorem _root_.solution {a n : ℕ} (M : Matrix (Fin n) (Fin n) F) (hM : InParM a M) :
    ∀ v ∈ headSub a n, Matrix.toLin' M v ∈ headSub a n := by
  intro v hv
  rw [mem_headSub] at hv ⊢
  intro i hi
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : (j : ℕ) < a
  · rw [hM i j hj hi, zero_mul]
  · rw [hv j (by omega), mul_zero]
end GlobalTheory.Shin.PrimOrth

-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.deepSub_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:04:28.478062+00:00
-- url     : https://prove2.me/submissions/5ac30e25-e8bb-43b3-ad2c-54bc01d9e7a0

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {N : ℕ} (R : Finset (Fin N × Fin N))
variable {R}
variable (R) (ι : Type)
variable {R ι}
namespace GlobalTheory.LoopV.Cover
theorem _root_.solution (i j : ℕ) (x y : ι → Matrix (Fin N) (Fin N) ℂ) (hx : x ∈ deepSub R ι i)
    (hy : y ∈ deepSub R ι j) : x * y ∈ deepSub R ι (i + j + 1) := by
  intro v a c h
  rw [Pi.mul_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h1 : Deep R i a b
  · rw [hy v b c fun h2 => h (Deep.trans j b c h2 i a h1), mul_zero]
  · rw [hx v a b h1, zero_mul]
end GlobalTheory.LoopV.Cover

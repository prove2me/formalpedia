-- Prove2me | solution 1 for GlobalTheory.PrimInv.divS_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:14:37.956041+00:00
-- url     : https://prove2.me/submissions/4dfc3640-4461-4d5e-a3d0-c65f48ab7e57

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_83.hex_51.Thm_GlobalTheory_PrimInv_intS_one
import Theorems.hex_a8.hex_00.Thm_GlobalTheory_PrimInv_divS_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
variable {A : ValuationSubring Ω}
namespace GlobalTheory.PrimInv
theorem _root_.solution {c : Ω} {Y : HahnSeries ℚ Ω} (hY : DivS A c Y) (k : ℕ) : DivS A (c ^ k) (Y ^ k) := by
  induction k with
  | zero =>
    intro r
    exact ⟨(1 : HahnSeries ℚ Ω).coeff r, intS_one r, by simp⟩
  | succ k ih => rw [pow_succ, pow_succ]; exact divS_mul ih hY
end GlobalTheory.PrimInv

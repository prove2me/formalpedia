-- Prove2me | solution 1 for GlobalTheory.PrimInv.intS_hsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:31:34.66066+00:00
-- url     : https://prove2.me/submissions/ef4e8b19-35b4-413e-82b3-422182d13e66

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_a5.hex_40.Thm_GlobalTheory_PrimInv_intS_pow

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
theorem _root_.solution {X : HahnSeries ℚ Ω} (hX : 0 < X.orderTop) (h : IntS A X) :
    IntS A (HahnSeries.SummableFamily.powers X).hsum := by
  intro r
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum]
  exact Finset.sum_induction _ (· ∈ A) (fun _ _ => add_mem) (zero_mem A) (fun k _ => by
    rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hX]; exact intS_pow h k r)
end GlobalTheory.PrimInv

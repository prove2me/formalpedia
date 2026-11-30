-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_sum_types_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:47.801559+00:00
-- url     : https://prove2.me/submissions/ed9e3558-150d-44c8-a9cf-719e3c7cbcba

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_1b.hex_6d.Thm_Formalism_HermitianLatticeCounting_Final_S7_typeCount


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (q : ℕ) (T : ∀ J : ℕ, Composition J → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ J ∈ Finset.Icc 1 q, ∀ c, T J c ≤ B) : ∑ J ∈ Finset.Icc 1 q, ∑ c, T J c ≤ 2 ^ q * B := by
  calc ∑ J ∈ Finset.Icc 1 q, ∑ c, T J c ≤ ∑ J ∈ Finset.Icc 1 q, (Fintype.card (Composition J) : ℝ≥0∞) * B := by
        refine Finset.sum_le_sum fun J hJ => ?_
        refine le_trans (Finset.sum_le_sum fun c _ => h J hJ c) ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
    _ = ((∑ J ∈ Finset.Icc 1 q, Fintype.card (Composition J) : ℕ) : ℝ≥0∞) * B := by
        rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ 2 ^ q * B := by
        refine mul_le_mul_left ?_ _
        have := Formalism.HermitianLatticeCounting.Final.S7.typeCount q
        exact_mod_cast this
end Formalism.MainNotions.LeviCoordinates

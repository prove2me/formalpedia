-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_count_of_pack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:16:01.041901+00:00
-- url     : https://prove2.me/submissions/3fc0928d-3e98-44a1-90b2-e0e954f09f21

import Definitions.hex_b3.hex_e4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReducedFacts
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Definitions.hex_4b.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuCountOfPack
import Theorems.hex_7d.hex_f9.Thm_Formalism_HermitianLatticeCounting_Final_S7_farCount
import Theorems.hex_85.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_card_infinite_places_le_degree
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hn : 1 ≤ X.I.n) (S : CSize X) (hst : S.Strata) (hP : S.PackCount) (y : X.I.GA) :
    X.FarCount (cu.Act X (S.tau1 y)) (2 * (X.I.n : ℝ) ^ 2) {y} := by
  intro x hx r hr T hT
  obtain rfl : x = y := hx
  have hτ := hst.2.2.2.2.2.1 x
  have hs : (1 : ℝ) ≤ Real.sqrt (X.I.n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have h1 := hP x r hr T hT
  have h2 := Formalism.HermitianLatticeCounting.Final.S7.farCount (InfinitePlace X.I.F) X.I.n r (S.tau1 x) (Real.sqrt (X.I.n : ℝ)) hτ.1
    (by linarith [hτ.2]) hs hr
  have hsq1 : S.tau1 x ^ 2 ≤ 1 := pow_le_one₀ hτ.1.le (by linarith [hτ.2])
  have hbase1 : 1 ≤ 3 * Real.sqrt (X.I.n : ℝ) / S.tau1 x ^ 2 := by
    have := hτ.1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hA : (3 * Real.sqrt (X.I.n : ℝ) / S.tau1 x ^ 2) ^ (2 * X.I.n ^ 2 * Fintype.card (InfinitePlace X.I.F)) ≤
      cu.Act X (S.tau1 x) :=
    pow_le_pow_right₀ hbase1 (Nat.mul_le_mul_left _ (card_infinite_places_le_degree X.I))
  calc (T.card : ℝ) ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ cu.Act X (S.tau1 x) * Real.exp (2 * (X.I.n : ℝ) ^ 2 * ∑ v, r v) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
end Formalism.MainNotions.LeviCoordinates

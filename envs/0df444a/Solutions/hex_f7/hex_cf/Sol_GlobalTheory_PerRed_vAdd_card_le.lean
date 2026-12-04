-- Prove2me | solution 1 for GlobalTheory.PerRed.vAdd_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:57:59.536357+00:00
-- url     : https://prove2.me/submissions/4a7c290d-be5c-434c-8c10-a1ad7dc6ce41

import Mathlib
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_76.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRep
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fb.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGuard
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_8f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodZeroOfClassPeriodDecompositionAl
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_PerRed_vAdd_nat
import Theorems.hex_2d.hex_cf.Thm_Formalism_BasicNotions_DGamMink_padicValNat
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
open GlobalTheory GlobalTheory.PerRed
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.Forms Matrix NumberField
open scoped BigOperators
attribute [local instance] MemberForms.clsPFin
namespace GlobalTheory.PerRed
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) (n d : ℕ) (hn : n ≠ 0) (hd : n ∣ d) (hd0 : d ≠ 0) :
    (vAdd (D.plEq w) (n : D.what₂.LL) : ℝ) ≤
      (D.what₂.places.ramIdx w : ℝ) * (padicValNat (D.what₂.places.resChar w) d : ℝ) := by
  have h1 := vAdd_nat D w n hn
  have h2 := vAdd_nat D w d hd0
  have h3 : padicValNat (D.what₂.places.resChar w) n ≤ padicValNat (D.what₂.places.resChar w) d := by
    have : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    exact (padicValNat_dvd_iff_le hd0).mp (dvd_trans pow_padicValNat_dvd hd)
  rw [h1, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h3) (by positivity)
end GlobalTheory.PerRed

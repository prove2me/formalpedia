-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.XX_not_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:31.605827+00:00
-- url     : https://prove2.me/submissions/1bdf76df-c2e4-422b-90ba-97b5a7dde588

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Theorems.hex_f9.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BiadditiveBalancedSeries_ev_XX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
variable {O : Type} [CommRing O] [StarRing O] {k : Type} [Field k] [CharZero k] {d n : ℕ}
omit [CharZero k]
namespace GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
theorem _root_.solution (i j : Fin d) (hij : i ≠ j) :
    ev (n := 2) ![pt k d 1, pt k d 0] (X ((0 : Fin 2), i) * X ((1 : Fin 2), j) : PS k 2 d) ≠
      X ((0 : Fin 2), i) * X ((1 : Fin 2), j) := by
  classical
  rw [ev_XX _ _ (cc_pt 1) (cc_pt 0)]
  intro h
  simp only [pt, X_def, monomial_mul_monomial, mul_one] at h
  have h2 := congrArg (coeff (Finsupp.single ((0 : Fin 2), i) 1 + Finsupp.single ((1 : Fin 2), j) 1)) h
  rw [coeff_monomial_same, coeff_monomial_ne] at h2
  · exact zero_ne_one h2
  · intro h3
    have h4 := DFunLike.congr_fun h3 ((0 : Fin 2), i)
    simp [hij.symm] at h4
end GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries

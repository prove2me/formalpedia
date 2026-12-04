-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.val_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:23:12.958495+00:00
-- url     : https://prove2.me/submissions/637866ff-451c-4ed2-acda-b62d3aaecd3c

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_56.hex_8c.Thm_Formalism_MainNotions_G_CmpJ_val_inv
import Theorems.hex_9e.hex_4d.Thm_Formalism_MainNotions_G_CmpJ_val_pow
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {LL O Kf : Type} [Field LL] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (val : AddValuation LL (WithTop ℤ)) {x : LL} {m : ℤ} (hx : val x = (m : WithTop ℤ)) (n : ℤ) :
    val (x ^ n) = ((n * m : ℤ) : WithTop ℤ) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact val_pow val hx k
  | negSucc k =>
    rw [zpow_negSucc, val_inv val (val_pow val hx (k + 1))]
    congr 1
    rw [Int.negSucc_eq]
    push_cast
    ring
end Formalism.MainNotions.G.CmpJ

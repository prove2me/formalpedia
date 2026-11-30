-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.starC_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:43:06.765711+00:00
-- url     : https://prove2.me/submissions/4f1eef3b-d2e1-441d-bfcc-27c6185d24b2

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Theorems.hex_a1.hex_6a.Thm_GlobalTheory_UPel_HT_Datum_adjE_smul
import Theorems.hex_b1.hex_87.Thm_GlobalTheory_UPel_HT_Datum_coe_starC
import Theorems.hex_70.hex_58.Thm_GlobalTheory_UPel_HT_Datum_coe_actInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (x : D.F) :
    (D.starC (algebraMap D.F D.endO x)).unop = algebraMap D.F D.endO (IsCMField.complexConj D.F x) := by
  let L : D.endO →ₗ[ℚ] D.endO :=
    { toFun := fun g => (D.starC g).unop
      map_add' := fun g h => by rw [map_add, MulOpposite.unop_add]
      map_smul' := fun q g => Subtype.ext (D.adjE_smul q g) }
  have h : L.comp D.actFL = D.actFL.comp (GlobalTheory.LKTrip.conjQ D.F).toLinearMap := by
    refine (integralBasis D.F).ext fun i => ?_
    show (D.starC (D.actFL (integralBasis D.F i))).unop = D.actFL (IsCMField.complexConj D.F (integralBasis D.F i))
    rw [integralBasis_apply]
    erw [← D.bar_eq, D.actFL_coe, D.actFL_coe]
    apply Subtype.ext
    rw [D.coe_starC, D.coe_actInt, D.coe_actInt, D.adjE_actQ, D.star_F, MulOpposite.unop_op]
  exact LinearMap.congr_fun h x
end Datum
end GlobalTheory.UPel.HT

-- Prove2me | solution 1 for GlobalTheory.GoodLat.Obj.integralCuspFormsFullLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:24:11.317817+00:00
-- url     : https://prove2.me/submissions/0801dfb7-4c66-4de2-bca7-8b4f5e966e9a

import Mathlib
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfPow
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCuspFormsFullLattice
import Theorems.hex_39.hex_45.Thm_GlobalTheory_GoodLat_Obj_nV_pos
import Theorems.hex_ac.hex_a4.Thm_Formalism_L2_Col_nV_pos
import Theorems.hex_c1.hex_cb.Thm_Formalism_MainNotions_DIV_Cons_kaWt_n
import Theorems.hex_59.hex_ed.Thm_GlobalTheory_SupFull_fullAt_of_pins
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Obj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
namespace GlobalTheory.GoodLat.Obj
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice.IntegralCuspFormsFullLattice := fun D hK hn T hT j hj => by
  have h := GlobalTheory.SupFull.fullAt_of_pins D T hT.pins j hj (hT.unf j hj _ T.good_σ₀) (DIV.Cons.kaWt D hK hn j)
    (by rw [DIV.Cons.kaWt_n]; exact nV_pos D)
  have h' : GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice.SupLatticeFullAt T j (GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice.kappaExp D hK hn j) (DIV.Cons.kaWt D hK hn j).n := h
  rwa [DIV.Cons.kaWt_n] at h'
end GlobalTheory.GoodLat.Obj

-- Prove2me | solution 1 for Formalism.L2.Pj.nval_alg_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:32:40.359132+00:00
-- url     : https://prove2.me/submissions/de05a893-9de8-401d-b7d7-e1b9184cc9a5

import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftUnit
import Definitions.hex_39.hex_3a.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftInSt
import Definitions.hex_29.hex_d1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelSt
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_f4.hex_93.Thm_Formalism_L2_Pj_vV_alg_of_addVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
namespace Formalism.L2.Pj
theorem _root_.solution {T : CDVR} (x : T.V) : 0 ≤ nval T.V 1 (algebraMap T.V T.Fr x) := by
  by_cases hx : x = 0
  · rw [hx, map_zero, nval_zero]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (mt (IsDiscreteValuationRing.addVal_eq_top_iff).1 hx)
    have h0 : algebraMap T.V T.Fr x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.V T.Fr)).2 hx
    rw [nval_of_ne h0, vV_alg_of_addVal hk.symm]
    exact EReal.coe_nonneg.2 (by positivity)
end Formalism.L2.Pj

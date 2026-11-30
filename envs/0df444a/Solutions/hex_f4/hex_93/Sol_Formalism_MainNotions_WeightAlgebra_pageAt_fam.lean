-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.pageAt_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:07:01.354251+00:00
-- url     : https://prove2.me/submissions/4e691ff8-0391-41d6-a99e-46bf42c2e8ee

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] PJ.rF PJ.aF PJ.aFO PJ.stF
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.WeightAlgebra
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) {C2 A2 : ℝ} (hC : Fm.CP = C2) (hA : Fm.eP = A2) (x : ℝ) (hx : Fm.x1 < x)
    (i : Fm.Ix x) : PageAt (Fm.L x i) C2 A2 := by
  refine ⟨Fm.params x hx i, Fm.parT x hx i, Fm.sizes x hx i, ?_, ?_⟩
  · rw [← hC]
    unfold Formalism.MainNotions.FamP.CP
    rw [← Fm.parT_K x hx i]
    rfl
  · rw [← hA]
    unfold Formalism.MainNotions.FamP.eP
    rw [← Fm.parT_K x hx i]
    rfl
end Formalism.MainNotions.WeightAlgebra

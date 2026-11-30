-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.closed_fixed_power_of_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:58.549504+00:00
-- url     : https://prove2.me/submissions/7a6fffff-93d7-4732-82a1-360857ec553d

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
theorem _root_.solution {𝒪 : ObjClass} (h : ClosedFormProjectorBound 𝒪) (𝒞 : Formalism.MainNotions.FamClass) :
    ClosedFixedPowerForm 𝒪 𝒞 := by
  intro A
  obtain ⟨s, hs⟩ := h A
  refine ⟨s, ?_⟩
  unfold Formalism.MainNotions.Closed
  refine ⟨1 / 53, by norm_num, fun eps he1 he2 => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm CH _ _ => ?_⟩⟩
  intro K H Cq Aq hK BF PF XF hO hAd
  obtain ⟨x0, hx0⟩ := hs K H Cq Aq hK (Fm.Ct + 1) eps he1 (by linarith)
  obtain ⟨x0', hx0'⟩ := hAd
  refine ⟨max x0 x0', fun x hx hxx i => ?_⟩
  exact hx0 (Fm.D x i) (Fm.L x i) (BF x hx i) (PF x hx i) (XF x hx i) (hO x hx i) (Fm.L_eps x i)
    (by rw [Fm.L_x x i hx]; exact le_trans (le_max_left _ _) hxx)
    (hx0' x hx (le_trans (le_max_right _ _) hxx) i)
end Formalism.MainNotions.WeightAlgebra

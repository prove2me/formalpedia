-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.ClosedFixedPowerForm.fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:58:38.681633+00:00
-- url     : https://prove2.me/submissions/b1b5faa7-d0c7-4919-88b2-27ec9d700e70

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
namespace ClosedFixedPowerForm
theorem _root_.solution {𝒪 : ObjClass} {𝒞 : Formalism.MainNotions.FamClass} (h : ClosedFixedPowerForm 𝒪 𝒞) (K : KAdm) (H : KHyp) (A : ℝ)
    (hK : 2 ≤ K.CRm) : ∃ Ch Ah : ℝ, ∀ Cq Aq : ℝ, ∃ C2 A2 CR Bx : ℝ,
    Formalism.MainNotions.Closed 𝒞 (fun Fm CH => DeterminantValueFamily 𝒪 K H Ch Ah Cq Aq C2 A2 CR Bx A Fm CH) := by
  obtain ⟨s, hs⟩ := h A
  unfold Formalism.MainNotions.Closed at hs
  obtain ⟨ε1, hε1, hc⟩ := hs
  refine ⟨s.Ch K H, s.Ah K.deg H.deg, fun Cq Aq =>
    ⟨s.C2 K H Cq Aq, s.A2 K.deg H.deg Aq, s.CR K.deg H.deg Aq, s.Bx K.deg H.deg Aq, ?_⟩⟩
  unfold Formalism.MainNotions.Closed
  refine ⟨ε1, hε1, fun eps he1 he2 => ?_⟩
  obtain ⟨Kt, hKt⟩ := hc eps he1 he2
  exact ⟨Kt, fun Fm CH hC hL => hKt Fm CH hC hL K H Cq Aq hK⟩
end ClosedFixedPowerForm
end Formalism.MainNotions.WeightAlgebra

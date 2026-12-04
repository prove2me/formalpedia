-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.mem_of_hasVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:28.688635+00:00
-- url     : https://prove2.me/submissions/cc7b6904-2100-4751-b300-9b731e78053d

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatios
import Definitions.hex_d9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullback
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
import Definitions.hex_cc.hex_f9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfB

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
theorem _root_.solution {M : RatModel o Ω} {H : LB M.Z} {e : H.ι → Ω} {s : H.Sec} {x : Ω} (hv : M.HasVal e s x)
    {i : H.ι} {z : M.Z} (hz : z ∈ H.U i) : x / e i ∈ M.O z := by
  exact RatModel.mem_O.mpr ⟨H.U i, s.f i, hz, hv i ⟨z, hz⟩⟩
end PositivityTheory.UnitarySelfGeneration.FrameHeightScaling

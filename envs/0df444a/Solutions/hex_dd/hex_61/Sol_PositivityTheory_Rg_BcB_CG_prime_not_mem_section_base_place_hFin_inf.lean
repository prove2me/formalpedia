-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.prime_not_mem_section_base_place.hFin_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:55:31.874132+00:00
-- url     : https://prove2.me/submissions/249577fc-b3ee-4b5f-b7f3-75a3691d4527

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
import Definitions.hex_67.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_IntegrableTens
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.prime_not_mem_section_base_place
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace PositivityTheory.Rg.BcB.CG.prime_not_mem_section_base_place
theorem _root_.solution (A : GL (Fin a) (Cinf E)) (B : GL (Fin b) (Cinf E)) (y : H E a b) :
    hFin ((infGL E a A, infGL E b B)⁻¹ * y) = hFin y := by
  show (gFin ((infGL E a A)⁻¹ * y.1), gFin ((infGL E b B)⁻¹ * y.2)) = (gFin y.1, gFin y.2)
  have h1 : gFin (infGL E a A) = 1 := pFin_infGL A
  have h2 : gFin (infGL E b B) = 1 := pFin_infGL B
  rw [map_mul, map_mul, map_inv, map_inv, h1, h2, inv_one, inv_one, one_mul, one_mul]
end PositivityTheory.Rg.BcB.CG.prime_not_mem_section_base_place

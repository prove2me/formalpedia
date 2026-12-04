-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.common_of_objectsExist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:53.790969+00:00
-- url     : https://prove2.me/submissions/554fa190-2ff9-45c8-8ed1-f07e0066ee9f

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_ObjExCompare_hyp_iff
import Theorems.hex_6b.hex_23.Thm_GlobalTheory_ObjExCompare_winOK_iff
import Theorems.hex_a1.hex_09.Thm_GlobalTheory_ObjExCompare_card_codeOf
import Theorems.hex_ca.hex_1c.Thm_GlobalTheory_ObjExCompare_range_iff
import Theorems.hex_65.hex_16.Thm_GlobalTheory_ObjExCompare_from_of_over
import Theorems.hex_44.hex_9e.Thm_Formalism_HC_Frame_val_ofNat_of_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution {Q : PtProp} (h : ObjectsExist Q) : Common Q := by
  obtain ⟨Cdg, -, h⟩ := h
  refine ⟨1, one_pos, fun eps C8 c6 Cb h1 _ h3 h4 => ?_⟩
  obtain ⟨K0, h⟩ := h eps h1 h3 C8 h4
  refine ⟨K0, fun C hC h8 hL => ?_⟩
  subst h8
  obtain ⟨c1, h⟩ := h C hC rfl hL
  refine ⟨c1, fun cD hcD => ?_⟩
  obtain ⟨c2, h⟩ := h cD hcD
  refine ⟨c2, fun ch hch => ?_⟩
  obtain ⟨x0, h⟩ := h ch hch
  obtain ⟨x1, hx1⟩ := hyp_iff eps c6 Cb h1
  refine ⟨Cdg, max x0 x1, fun s R H q0 a b M c hs hx hR hT hH hr hw hM hc => ?_⟩
  have hA := ((hx1 C s R H q0 hs ((le_max_right _ _).trans hx)).1 ⟨hT, hH, hr⟩).1
  obtain ⟨off, h⟩ := h s hs ((le_max_left _ _).trans hx) R hR H q0 _ hA _ _ ((winOK_iff C s H a b).1 hw) (codeOf c hc)
    ((card_codeOf c hc).trans hM)
  refine ⟨off, fun u0 hu => ?_⟩
  obtain ⟨T, p, hO, -, hV, hQ, hP, hTr, hD⟩ := h (R.ofNat u0)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := from_of_over hA a b c hc hO
  rw [Formalism.HC.Frame.val_ofNat_of_lt R.toFrame hu] at a3
  have hrg := (range_iff hC p.L).2 fun u => by
    obtain ⟨w, hw⟩ := a6 u
    rw [hw, a1, a3.1]
    exact hTr w
  exact ⟨p, a1, hV, a2, a3, a4, a5, hQ, hP, hrg.1, hrg.2, hD⟩
end GlobalTheory.ObjExCompare

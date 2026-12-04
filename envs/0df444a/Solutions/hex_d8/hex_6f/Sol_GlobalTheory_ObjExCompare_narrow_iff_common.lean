-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.narrow_iff_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:46:46.851039+00:00
-- url     : https://prove2.me/submissions/dde15a48-116e-4ff3-ad35-124c6de30f02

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
import Theorems.hex_44.hex_9e.Thm_Formalism_HC_Frame_val_ofNat_of_lt
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_41.hex_3a.Thm_GlobalTheory_EX_TieSame_same_of_from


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
theorem _root_.solution (Q : PtProp) : ObjExNarrow Q ↔ Common (Q.and OffCanon) := by
  refine ⟨fun ⟨ε0, h0, h⟩ => ⟨ε0, h0, fun eps C8 c6 Cb h1 h2 h3 h4 => ?_⟩,
    fun ⟨ε0, h0, h⟩ => ⟨ε0, h0, fun eps C8 c6 Cb h1 h2 h3 h4 => ?_⟩⟩
  all_goals
    obtain ⟨K0, h⟩ := h eps C8 c6 Cb h1 h2 h3 h4
    refine ⟨K0, fun C hC h8 hL => ?_⟩
    obtain ⟨c1, h⟩ := h C hC h8 hL
    refine ⟨c1, fun cD hcD => ?_⟩
    obtain ⟨c2, h⟩ := h cD hcD
    refine ⟨c2, fun ch hch => ?_⟩
    obtain ⟨Cdg, x0, h⟩ := h ch hch
  · refine ⟨Cdg, x0, fun s R H q0 a b M c hs hx hR hT hH hr hw hM hc => ?_⟩
    have hn : 0 < R.n := R.ord_pos
    obtain ⟨p0, b1, b2, -, b4, b5, -⟩ := h s R H q0 a b M c 0 hs hx hR hT hH hr hw hM hc hn
    refine ⟨fun j n => p0.ta.Gx.off j (false, (p0.D.R.ofNat n : G.HH p0.D)), fun u0 hu => ?_⟩
    obtain ⟨p, a1, a2, a3, a4, a5, a6, a7⟩ := h s R H q0 a b M c u0 hs hx hR hT hH hr hw hM hc hu
    refine ⟨p, a1, a2, a3, a4, a5.1, fun j t => ?_, ⟨a6, a5.2⟩, a7⟩
    have hS := GlobalTheory.EX.TieSame.same_of_from C cD ch p p0 R H a b M c u0 0 (a1.trans b1.symm) a2 b2 a4 b4 a5 b5
    refine hS.2.2.2.2.2.2.2.2.2.2.2.2.1 j t _ (Formalism.HC.Frame.val_ofNat_of_lt _ ?_).symm
    rw [← hS.1]
    exact Formalism.HC.Frame.A.val_lt t
  · refine ⟨Cdg, x0, fun s R H q0 a b M c u0 hs hx hR hT hH hr hw hM hc hu => ?_⟩
    obtain ⟨off, h⟩ := h s R H q0 a b M c hs hx hR hT hH hr hw hM hc
    obtain ⟨p, a1, a2, a3, a4, a5, -, a7, a8⟩ := h u0 hu
    exact ⟨p, a1, a2, a3, a4, ⟨a5, a7.2⟩, a7.1, a8⟩
end GlobalTheory.ObjExCompare

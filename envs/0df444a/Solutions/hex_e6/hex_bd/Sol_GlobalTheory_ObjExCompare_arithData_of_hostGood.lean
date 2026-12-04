-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.arithData_of_hostGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:24:49.4824+00:00
-- url     : https://prove2.me/submissions/fefa31e6-5732-4da2-b8b8-7e2d0c26ed8a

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
import Theorems.hex_2a.hex_0d.Thm_GlobalTheory_ObjExCompare_one_lt_condE
import Theorems.hex_3f.hex_e0.Thm_GlobalTheory_ObjExCompare_modEq_one_iff
import Theorems.hex_c1.hex_fc.Thm_GlobalTheory_ObjExCompare_isOrigins_bsH
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
private theorem one_lt_lcm (H : Host R) : 1 < Nat.lcm 15 (condE H) :=
  lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.lcm_pos (by norm_num) (one_lt_condE H).le) (Nat.dvd_lcm_left 15 _))
private theorem four_dvd_cond (H : Host R) : 4 ∣ H.QS * H.q * H.d :=
  ((Dvd.dvd.trans ⟨2 ^ R.e, by ring⟩ H.tower_dvd : 4 ∣ H.QS).mul_right _).mul_right _
end GlobalTheory.ObjExCompare
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution {C : FC} {s : Scale} {H : Host R} {q0 : ℕ} {c6 Cb : ℝ} (hT : H.CT2 = C.CT2)
    (h : HostGood s C.P.Cpde 4 c6 Cb H q0) (hr : LeastPrimeCong H q0) (hF : FewBad H s Arith.bsH) :
    ArithData C s H q0 Arith.bsH := by
  obtain ⟨hv, -, -, hc, hqd, hbox, hdl, -, -, hdis, hπ, ⟨hp, hp'⟩, ⟨hq, hm, hq8, -, -⟩, hl⟩ := h
  have h1 := one_lt_condE H
  refine ⟨hv, hT, hbox, hdl, hqd, hc, isOrigins_bsH _, hF, hπ, hdis,
    ⟨(modEq_one_iff (one_lt_lcm H)).2 hp, (modEq_one_iff (one_lt_lcm H)).2 hp'⟩,
    ⟨hq, ?_, ?_, hr⟩, hl⟩
  · have h4 : 4 ∣ H.QS * H.q * H.d := four_dvd_cond H
    have h5 : q0 % 4 = 1 := by rw [← Nat.mod_mod_of_dvd q0 h4, hm]
    have := hq.two_le
    omega
  · unfold condE
    exact_mod_cast hq8
end GlobalTheory.ObjExCompare

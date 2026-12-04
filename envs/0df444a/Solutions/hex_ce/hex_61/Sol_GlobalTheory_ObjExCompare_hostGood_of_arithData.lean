-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.hostGood_of_arithData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:30:07.96186+00:00
-- url     : https://prove2.me/submissions/cc792719-b5aa-478d-b01b-09a40f8f4033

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
import Theorems.hex_dc.hex_59.Thm_GlobalTheory_ObjExCompare_hostArith_of
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_ObjExCompare_LeastPrimeCong_facts
import Theorems.hex_86.hex_44.Thm_GlobalTheory_ObjExCompare_level_of_arithData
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
end GlobalTheory.ObjExCompare
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution {C : FC} {s : Scale} {H : Host R} {q0 : ℕ} {c6 Cb : ℝ}
    {bs : R.A → R.A → R.A} (h : ArithData C s H q0 bs)
    (h2 : H.secondSet_card_lower_bound) (h6 : ThinOK s c6 H) (hb : BadOK s Cb H) :
    H.CT2 = C.CT2 ∧ HostGood s C.P.Cpde 4 c6 Cb H q0 ∧ LeastPrimeCong H q0 := by
  have hlv := level_of_arithData h
  obtain ⟨hv, hT, hbox, hdl, hqd, hc, -, -, hπ, hdis, ⟨hp, hp'⟩, ⟨hq, -, hq8, hr⟩, hl⟩ := h
  have h1 := one_lt_condE H
  have hf := LeastPrimeCong.facts hr
  refine ⟨hT, ⟨hv, hostArith_of H (fun i => ?_) hlv, h2, hc, hqd, hbox, hdl, h6, hb, hdis, hπ,
    ⟨(modEq_one_iff (one_lt_lcm H)).1 hp, (modEq_one_iff (one_lt_lcm H)).1 hp'⟩,
    ⟨hq, (modEq_one_iff h1).1 hf.1, ?_, hf.2.1, hf.2.2⟩, hl⟩, hr⟩
  · obtain ⟨π, a1, a2, -⟩ := hπ i
    exact ⟨π, a1, a2⟩
  · unfold condE at hq8
    exact_mod_cast hq8
end GlobalTheory.ObjExCompare

-- Prove2me | Theorems.hex_18.hex_4d.Thm_P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_lat_gmap__98b0f29370ce
-- name    : P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_lat_gmap__98b0f29370ce
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:06:28.495141+00:00
-- url     : https://prove2.me/theorems/184d17a9-08d9-5fa7-9dee-61801992a80d
-- title:
--   P2 M Positivity Theory Rg Ud Form U Lift2 Av A lat gmap  98b0f29370ce: P2 M Positivity Theory Rg Ud Form U Lift2 Av A lat gmap  98b0f29370ce
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Lift2 Av A lat gmap  98b0f29370ce construction uses the P2 M Positivity Theory Rg Ud Form U Lift2 Av A lat gmap  98b0f29370ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/SummandInv.lean#L164-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/SummandInv.lean#L164-L170

import Definitions.hex_b8.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SumCharEqZero
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SummandInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open scoped Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.AvA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_lat_gmap__98b0f29370ce (g : GL (Fin n) k) (A : AddSubgroup (Fin n → k)) (hA : Lat A) : Lat (gmap g A) := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Lift2».«AvA».«lat_gmap'» := P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_lat_gmap__98b0f29370ce

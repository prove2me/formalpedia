-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.locBHyp_of_LocB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:50:05.010927+00:00
-- url     : https://prove2.me/submissions/2de315fc-4c6d-47dd-bb6f-525c7a6f51b4

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
import Theorems.hex_3f.hex_75.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_dP_le
import Theorems.hex_49.hex_3b.Thm_Formalism_MainNotions_ModuliIntegralCharts_Prov_dP_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution {D : D7} {r j p : ℕ} {L : ModuliIntegralCharts.Loc D r j p} (B : BoundaryLocalData.LocB D L) : LocBHyp D L where
  be_val := fun _ y a b => ⟨B.tau y a (B.phi y b), B.be_tau y a b⟩
  psiV_val := fun _ y a => ⟨B.mulC y a (BoundaryLocalData.w0 D • a), B.psiV_def y a⟩
  oX := ⟨B.oX, B.oX_inv, fun _ φ => ⟨B.secOf φ, B.nrm_secOf φ⟩⟩
  keySh_inv := B.keySh_inv
  dP_le := fun y => by have := B.dimB_add y; omega
  th_ne := fun y nW => by
    by_cases h : B.th1 y nW = 0
    · exact Or.inr fun n hn => by rw [B.vth_def y nW n hn, h, map_zero]
    · exact Or.inl ⟨_, h⟩
  intJet_free := B.intJet_free
end Formalism.MainNotions.DIV.Inh

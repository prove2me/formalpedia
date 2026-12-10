-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.LayerTwoModel.exists_tied_of_isRecG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:49:06.915058+00:00
-- url     : https://prove2.me/submissions/0c33e7a0-562b-4477-8467-6c824945f42b

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Theorems.hex_9b.hex_54.Thm_GlobalTheory_Mem_Top_Bl_LayerTwoModel_isRecG_retie
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_7d.hex_dc.Thm_Formalism_L2_G_CmpHyp0P_toHyp0
import Theorems.hex_f5.hex_cc.Thm_Formalism_L2_G_Cmp_CmpHyp0_toHyp
import Theorems.hex_ce.hex_fd.Thm_Formalism_L2_G_isHyperbolicAt_rec_of_placeIdentification
import Theorems.hex_25.hex_a6.Thm_Formalism_L2_G_pos_C
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.LayerTwoModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
open Formalism.MainNotions.G Formalism.UG Formalism.L2.Forms Formalism.L2.G
namespace GlobalTheory.Mem.Top.Bl.LayerTwoModel
theorem _root_.solution {sc D Gt c H F} (h : IsRecG sc D Gt c H F) :
    ∃ g : GroupCompatibilityAll D Gt c, g.herm.lev0 = H.lev0 ∧ g.forms = F ∧ IsRecG sc D Gt c g.herm g.forms := by
  obtain ⟨D0, Lc, I, ψ, hd, H0, hL, T, B, hBs, hB, iK, lam, hK, hPos, CH, heq⟩ := h
  cases heq
  exact ⟨groupCompatibilityOfRecursion D0 sc 1 Lc I ψ hd _ hL _ B hBs hB (CH.toHyp0 fun u w hg v s x =>
      pos_C D0 sc 1 Lc I ψ hd _ hL B hBs hB iK lam hK hPos u w hg v s x).toHyp fun u w h => isHyperbolicAt_rec_of_placeIdentification D0 u w h (I u w h),
    rfl, rfl, isRecG_retie ⟨D0, Lc, I, ψ, hd, _, hL, _, B, hBs, hB, iK, lam, hK, hPos, CH, rfl⟩ _⟩
end GlobalTheory.Mem.Top.Bl.LayerTwoModel

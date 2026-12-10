-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.LayerTwoModel.pinned_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:18:37.708259+00:00
-- url     : https://prove2.me/submissions/fe2ac83c-07ac-4602-958d-6c9e9621ab4c

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Theorems.hex_6b.hex_a0.Thm_GlobalTheory_Mem_Top_Bl_LayerTwoModel_above_auto
import Theorems.hex_33.hex_0a.Thm_GlobalTheory_Mem_Top_Bl_LayerTwoModel_vals_auto
import Theorems.hex_47.hex_92.Thm_GlobalTheory_Mem_Top_Bl_LayerTwoModel_roots_auto
import Theorems.hex_93.hex_0a.Thm_GlobalTheory_Mem_Top_Bl_LayerTwoModel_exists_over
import Theorems.hex_d9.hex_2c.Thm_GlobalTheory_Mem_Top_Bl_LayerTwoModel_under_mem
import Theorems.hex_53.hex_95.Thm_Formalism_CountingSumsFrames_ParamsIProof_half
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_half
import Theorems.hex_30.hex_dd.Thm_GlobalTheory_CharVal_exists_over
import Theorems.hex_ac.hex_03.Thm_GlobalTheory_HilbertRecip_exists_over
import Theorems.hex_01.hex_03.Thm_GlobalTheory_InfAdeleCM_exists_over
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_Mem_Chr_CharModel_exists_over
import Theorems.hex_22.hex_85.Thm_GlobalTheory_Mem_Top_Inh_exists_over
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_Mem_Top_TwFin_exists_over
import Theorems.hex_36.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722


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
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Mem.Top.Bl.LayerTwoModel
theorem _root_.solution (w : ColW B f T) : Pinned K B f T w ↔ TC.IsTw w.I ∧ ColIn.JetsIn w.I ∧ Half B w.I.sel := by
  refine ⟨fun ⟨p⟩ => ⟨p.isTw, p.jets, p.half⟩, fun ⟨a, b, c⟩ => ?_⟩
  obtain ⟨v₀, h₀⟩ := exists_over B.host.F B.host.pde_prime
  obtain ⟨v₁, h₁⟩ := exists_over B.host.F B.host.pde'_prime
  exact ⟨⟨a, b, (base_fields_primes_ok B w.px).1, above_auto w, c,
    ⟨_, _, under_mem w h₀, under_mem w h₁, fun v _ => w.I.sel v, fun v _ => w.I.sel v,
      fun v hv => ⟨above_auto w v, c v v₀ _ B.host.pde_prime hv h₀⟩,
      fun v hv => ⟨above_auto w v, c v v₁ _ B.host.pde'_prime hv h₁⟩⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun a P _ => vals_auto w a P, roots_auto w a⟩⟩
end GlobalTheory.Mem.Top.Bl.LayerTwoModel

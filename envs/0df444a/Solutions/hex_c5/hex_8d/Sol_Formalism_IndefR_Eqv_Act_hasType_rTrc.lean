-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.hasType_rTrc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:28:08.565566+00:00
-- url     : https://prove2.me/submissions/28243ab4-889f-43f8-bc1f-f1a54da177c8

import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_8d.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqAct
import Theorems.hex_c8.hex_7b.Thm_Formalism_IndefR_Eqv_Act_levFn_conj
import Theorems.hex_a7.hex_65.Thm_Formalism_IndefR_Eqv_Act_mem_levG_flag1
import Theorems.hex_f4.hex_a5.Thm_Formalism_IndefR_Eqv_Act_levChi_flag1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
namespace Formalism.IndefR.Eqv.Act
theorem _root_.solution {F : GA D V → ℂ} (hF : HasType V β (flag1L L) F) {κ : GA D V} (hκ : κ ∈ GfC V)
    (hκ' : finE V κ ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L) (c : ℂ) :
    HasType V β (flag1L L) (fun h => c * F (h * κ)) := by
  intro k hk h
  obtain ⟨hk1, hk2, hk3⟩ := mem_levG_flag1.1 hk
  have hki : (finE V κ)⁻¹ ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L := Subgroup.inv_mem _ hκ'
  have hm1 : (finE V κ)⁻¹ * finE V k ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L := Subgroup.mul_mem _ hki hk2
  have hk' : κ⁻¹ * k * κ ∈ levG V β (flag1L L) := by
    refine mem_levG_flag1.2 ⟨?_, ?_, ?_⟩
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hκ) hk1) hκ
    · rw [map_mul, map_mul, map_inv]; exact Subgroup.mul_mem _ hm1 hκ'
    · rw [map_mul, map_mul, map_inv, Formalism.L2.DIV.rTup_mul hm1 hκ', Formalism.L2.DIV.rTup_mul hki hk2,
        Formalism.L2.DIV.rTup_inv hκ', hk3, mul_one, inv_mul_cancel]
  have e1 := hF _ hk' (h * κ)
  rw [show h * κ * (κ⁻¹ * k * κ) = h * k * κ by group] at e1
  have e2 : levChi V β (flag1L L) (κ⁻¹ * k * κ) = levChi V β (flag1L L) k := by
    rw [levChi_flag1, levChi_flag1]
    unfold levChi
    rw [map_mul, map_mul, map_inv, levFn_conj hκ' hk2]
  show c * F (h * k * κ) = levChi V β (flag1L L) k * (c * F (h * κ))
  rw [e1, e2]; ring
end Formalism.IndefR.Eqv.Act

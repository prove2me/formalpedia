-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.inflation_unramified_closure_h2_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:04:31.575015+00:00
-- url     : https://prove2.me/submissions/aaa60180-ef64-4f2d-88a6-e2f57bbaf769

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Definitions.hex_ac.hex_53.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Brauer
import Theorems.hex_f8.hex_62.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_BrKer_eq_BrLK_Kn
import Theorems.hex_b8.hex_c4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_BrLK_mono
import Theorems.hex_46.hex_0b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kn_le_Kur
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos
import Theorems.hex_b0.hex_69.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_mem_BrKer
import Theorems.hex_99.hex_e3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layer_inflation_h2_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) :
    Bijective ((layerInf p K (MaximalUnramifiedExtension p K)).hom.H 2) := by
  refine ⟨layer_inflation_h2_injective, fun x => ?_⟩
  obtain ⟨L, h, hL, hN, hx⟩ := exists_mem_BrKer hK x
  rw [BrKer_eq_BrLK_Kn hK hL h] at hx
  exact BrLK_mono (Kn_le_Kur (degLK_pos hL)) hx
end ReciprocityTheory.DiscreteGroups.LocalClassField

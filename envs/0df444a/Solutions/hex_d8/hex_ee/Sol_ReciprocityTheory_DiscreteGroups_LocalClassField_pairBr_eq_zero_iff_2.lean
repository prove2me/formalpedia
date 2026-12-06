-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairBr_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:49.036202+00:00
-- url     : https://prove2.me/submissions/2bea55d3-e496-40e8-aaf6-3b9477ecbd27

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Theorems.hex_2f.hex_8f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normal_of_char
import Theorems.hex_bf.hex_12.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_cls_layer_eq_zero_iff
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_d2.hex_b4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_exists_defect_cocycle
import Theorems.hex_b5.hex_61.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_exists_defect_layer
import Theorems.hex_74.hex_a6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_exists_lift_layer
import Theorems.hex_4b.hex_07.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_kToLayer_rho
import Theorems.hex_51.hex_c0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_pairBr_eq_layerInf
import Theorems.hex_34.hex_a4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_discreteTopology_GalLK
import Theorems.hex_93.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_defect_cocycle
import Theorems.hex_fa.hex_c9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finite_GalLK
import Theorems.hex_99.hex_e3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layer_inflation_h2_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) (a : Kˣ) (χ : charGrp (GK p K))
    (hχ : ∀ g, χ.1 (Additive.ofMul g) = 0 ↔ g ∈ subG p K L) :
    pairBr p K a χ = 0 ↔ a ∈ normGrp p K L := by
  have hN : (subG p K L).Normal := normal_of_char χ hχ
  have hT : TrivOn p K L χ := fun g hg => (hχ g).2 hg
  have hF := finite_GalLK (K := K) hL
  have hD : DiscreteTopology (GalLK p K L) := discreteTopology_GalLK hL
  obtain ⟨tb, htb, htχ⟩ := RecCyc.exists_lift_layer χ hT
  obtain ⟨mb, hmb⟩ := RecCyc.exists_defect_layer χ tb htχ
  obtain ⟨z, hz, hza⟩ := RecCyc.exists_defect_cocycle (layer p K L) htb hmb (RecCyc.kToLayer p K L (Additive.ofMul a))
    (fun g => RecCyc.kToLayer_rho g _)
  have key := @RecCyc.cls_layer_eq_zero_iff p _ K L hL h a χ hχ hN (Fintype.ofFinite _) hD tb htχ mb hmb z hza
  rw [RecCyc.pairBr_eq_layerInf a χ tb htb htχ mb hmb z hz hza, ← key, ← Cx.cls_eq_zero_iff hz]
  exact ⟨fun h0 => layer_inflation_h2_injective (h0.trans (map_zero _).symm), fun h0 => by rw [h0, map_zero]⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField

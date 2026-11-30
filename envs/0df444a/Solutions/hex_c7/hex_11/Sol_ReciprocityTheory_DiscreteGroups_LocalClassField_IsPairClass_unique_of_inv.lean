-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.IsPairClass.unique_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:37:04.85126+00:00
-- url     : https://prove2.me/submissions/ef1051d6-5933-4b5c-a30c-7888d02dfe12

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Theorems.hex_07.hex_ca.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_defect_cls_eq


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
namespace IsPairClass
theorem _root_.solution {a : (kbarT p K).V} (ha : ∀ g, (kbarT p K).rho g a = a) {χ : charGrp (GK p K)}
    {c c' : Br p K} (h : IsPairClass p K a χ c) (h' : IsPairClass p K a χ c') : c = c' := by
  obtain ⟨t, m, z, hz, ht, htχ, hm, hzv, rfl⟩ := h
  obtain ⟨t', m', z', hz', ht', htχ', hm', hzv', rfl⟩ := h'
  exact defect_cls_eq (kbarT p K) ha ht ht' (fun g => (htχ g).trans (htχ' g).symm) hm hm' hz hz' hzv hzv'
end IsPairClass
end ReciprocityTheory.DiscreteGroups.LocalClassField

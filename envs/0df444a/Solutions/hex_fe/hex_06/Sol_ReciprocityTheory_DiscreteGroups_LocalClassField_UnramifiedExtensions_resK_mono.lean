-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions.resK_mono
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:31:49.706602+00:00
-- url     : https://prove2.me/submissions/0db39e50-84f1-4db0-935a-c9158bfa3635

import Definitions.hex_77.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrDefs
import Definitions.hex_0a.hex_93.Def_Lemmata_PadicNatCastNorm_NormNatCastOfNotDvd
import Definitions.hex_28.hex_bb.Def_Lemmata_FirstBlockLemmaC_Imports
import Definitions.hex_3d.hex_b5.Def_Lemmata_FirstBlockLemmaD_Imports
import Definitions.hex_10.hex_98.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormSubEqOneOfPowEqOne
import Theorems.hex_35.hex_74.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_mem_resK_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions
open _root_.Neutral.B1 ReciprocityTheory.DiscreteGroups.LocalClassField
variable {p : ℕ} [Fact p.Prime]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions
theorem _root_.solution {K L : IntermediateField ℚ_[p] (PadicAlgCl p)} (h : K ≤ L) : resK p K ≤ resK p L := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := (mem_resK_iff K c).1 hc
  exact (mem_resK_iff L _).2 ⟨x, h hx, rfl⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions

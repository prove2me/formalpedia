-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LatticeLastEntry.exists_le_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:38:37.039612+00:00
-- url     : https://prove2.me/submissions/088c74c9-5dce-4b30-8f47-ff0b5dd9fe5d

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LatticeLastEntry
open ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace PositivityTheory.jumpWindows.LatticeLastEntry
theorem _root_.solution {W : Set F} (hW : W ∈ 𝓝 (0 : F)) :
    ∃ r : F, r ≠ 0 ∧ {x : F | valuation F x ≤ valuation F r} ⊆ W := by
  obtain ⟨γ, hγ, hsub⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp hW
  obtain ⟨r0, hr0⟩ := ValuativeRel.valuation_surjective γ
  obtain ⟨π, hπ0, hπ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation F)
  have hr0' : r0 ≠ 0 := by
    rintro rfl
    exact hγ (by rw [← hr0, map_zero])
  refine ⟨r0 * π, mul_ne_zero hr0' hπ0, fun x hx => hsub ?_⟩
  have hlt : valuation F (r0 * π) < γ := by
    rw [map_mul, hr0]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 hγ) hπ1
  exact lt_of_le_of_lt hx hlt
end PositivityTheory.jumpWindows.LatticeLastEntry

-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_continuous_padic_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:54:29.312856+00:00
-- url     : https://prove2.me/submissions/2bd39185-a60d-4b74-88d2-6f1c0d1176e9

import Mathlib
import Definitions.hex_31.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportDefs
import Definitions.hex_05.hex_41.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportA
import Theorems.hex_06.hex_2e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_continuous_rational_hom_of_valuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
  (p : ℕ) [Fact p.Prime]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hp : valuation K (p : K) < 1) : ∃ f : ℚ_[p] →+* K, Continuous f := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  refine ⟨(UniformSpace.Completion.extensionHom (transportRatHom p K) (continuous_rational_hom_of_valuation p hp)).comp
    (Padic.withValRingEquiv (p := p)).symm.toRingHom, ?_⟩
  exact UniformSpace.Completion.continuous_extension.comp (Padic.withValUniformEquiv (p := p)).symm.continuous
end ReciprocityTheory.DiscreteGroups.LocalClassField

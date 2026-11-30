-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.Model.IsGalIso.symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:38:54.29916+00:00
-- url     : https://prove2.me/submissions/17956050-882e-47e5-b1bd-590ebb13fb10

import Mathlib
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime] (m : Model K p)
variable {m}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
namespace Model.IsGalIso
theorem _root_.solution {φ} (hφ : m.IsGalIso φ) (τ : GK p m.K') (x : AlgebraicClosure K) :
    m.E (φ.symm τ x) = τ (m.E x) := by
  rw [← hφ, MulEquiv.apply_symm_apply]
end Model.IsGalIso
end ReciprocityTheory.DiscreteGroups.LocalClassField

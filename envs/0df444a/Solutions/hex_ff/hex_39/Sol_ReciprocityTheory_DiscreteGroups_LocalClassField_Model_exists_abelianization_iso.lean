-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.Model.exists_abelianization_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:46.489791+00:00
-- url     : https://prove2.me/submissions/a77cb9d7-fb97-4766-96e2-073f1e2cc6f9

import Mathlib
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB
import Theorems.hex_b8.hex_e8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_topAb_iso
import Theorems.hex_39.hex_6e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_IsGalIso_galois_iso_isHomeomorph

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
namespace Model
theorem _root_.solution {φ} (hφ : m.IsGalIso φ) :
    ∃ ψ : Field.absoluteGaloisGroupAbelianization K ≃* GKab p m.K', IsHomeomorph ψ ∧
      ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ψ (toAb K g) = toAbK p m.K' (φ g) :=
  exists_topAb_iso φ hφ.galois_iso_isHomeomorph
end Model
end ReciprocityTheory.DiscreteGroups.LocalClassField

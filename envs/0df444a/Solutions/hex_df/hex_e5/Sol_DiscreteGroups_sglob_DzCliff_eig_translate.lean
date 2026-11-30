-- Prove2me | solution 1 for DiscreteGroups.sglob.DzCliff.eig_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:56.424748+00:00
-- url     : https://prove2.me/submissions/3bba8cb4-eb9b-43c6-aff7-2e4f06a20ff0

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff
import Definitions.hex_33.hex_ce.Def_Development_DiscreteGroups_GlobalIrreducibility_EigTranslate
import Theorems.hex_d9.hex_45.Thm_DiscreteGroups_sglob_DzCliff_conj_pow
import Theorems.hex_a2.hex_bb.Thm_DiscreteGroups_sglob_DzCliff_pow_apply_of_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace DiscreteGroups.sglob.DzCliff
theorem _root_.solution (ρ : Representation ℂ W V) (I : Subgroup W) [I.Normal] (φ : W) (q : ℕ)
    (hfrob : ∀ t ∈ I, ρ (φ * t * φ⁻¹) = ρ t ^ q) {η : W → ℂ} {v : V} (hv : ∀ t ∈ I, ρ t v = η t • v) (j : ℕ) :
    ∀ t ∈ I, ρ t (ρ (φ ^ j)⁻¹ v) = η t ^ q ^ j • ρ (φ ^ j)⁻¹ v := by
  intro t ht
  have e : t * (φ ^ j)⁻¹ = (φ ^ j)⁻¹ * (φ ^ j * t * (φ ^ j)⁻¹) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, conj_pow ρ I φ q hfrob j t ht,
    pow_apply_of_eig (hv t ht), map_smul]
end DiscreteGroups.sglob.DzCliff

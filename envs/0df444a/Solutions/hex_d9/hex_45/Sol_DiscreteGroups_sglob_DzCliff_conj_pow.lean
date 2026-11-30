-- Prove2me | solution 1 for DiscreteGroups.sglob.DzCliff.conj_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:19:39.584671+00:00
-- url     : https://prove2.me/submissions/bb222349-5049-4be2-9c88-1a9d23e78584

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff
import Definitions.hex_33.hex_ce.Def_Development_DiscreteGroups_GlobalIrreducibility_EigTranslate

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
theorem _root_.solution (ρ : Representation ℂ W V) (I : Subgroup W) [hI : I.Normal] (φ : W) (q : ℕ)
    (hfrob : ∀ t ∈ I, ρ (φ * t * φ⁻¹) = ρ t ^ q) (j : ℕ) :
    ∀ t ∈ I, ρ (φ ^ j * t * (φ ^ j)⁻¹) = ρ t ^ q ^ j := by
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    have hmem : φ ^ j * t * (φ ^ j)⁻¹ ∈ I := hI.conj_mem t ht (φ ^ j)
    have e : φ ^ (j + 1) * t * (φ ^ (j + 1))⁻¹ = φ * (φ ^ j * t * (φ ^ j)⁻¹) * φ⁻¹ := by group
    rw [e, hfrob _ hmem, ih t ht, ← pow_mul, pow_succ]
end DiscreteGroups.sglob.DzCliff

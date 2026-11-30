-- Prove2me | solution 1 for GroundTheory.LocalField.exists_lowerRamificationGroup_jump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:33:31.800481+00:00
-- url     : https://prove2.me/submissions/89c38efc-0d62-4115-b49e-053ae7caa79c

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Theorems.hex_73.hex_99.Thm_GroundTheory_LocalField_exists_lowerRamificationGroup_eq_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
namespace GroundTheory.LocalField
theorem _root_.solution (ψ : (L ≃ₐ[K] L) →* ℂˣ)
    (h0 : ¬ lowerRamificationGroup K L 0 ≤ ψ.ker) :
    ∃ j : ℕ, ¬ lowerRamificationGroup K L j ≤ ψ.ker ∧
      lowerRamificationGroup K L ((j : ℤ) + 1) ≤ ψ.ker := by
  classical
  obtain ⟨N, hN⟩ := exists_lowerRamificationGroup_eq_bot K L
  have hex : ∃ n : ℕ, lowerRamificationGroup K L n ≤ ψ.ker :=
    ⟨N, by rw [hN N le_rfl]; exact bot_le⟩
  set k := Nat.find hex with hk
  have hk0 : k ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [← hk, h] at this
    exact h0 (by exact_mod_cast this)
  refine ⟨k - 1, Nat.find_min hex (by omega), ?_⟩
  have := Nat.find_spec hex
  rw [← hk] at this
  convert this using 2
  omega
end GroundTheory.LocalField

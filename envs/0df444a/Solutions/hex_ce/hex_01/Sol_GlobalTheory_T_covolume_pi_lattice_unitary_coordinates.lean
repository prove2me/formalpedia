-- Prove2me | solution 1 for GlobalTheory.T.covolume_pi_lattice_unitary_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:14.775954+00:00
-- url     : https://prove2.me/submissions/2edbb15b-55da-4046-a079-26295bbed641

import Mathlib
import Definitions.hex_0b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumePiLatticeUnitaryCoordinates
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_ee.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumePiLatticeUnitaryCoordinatesStatement
import Theorems.hex_51.hex_88.Thm_GlobalTheory_CovPi_covolume_pi_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] (r s : β → ℕ) (Φ : ι → ((κ → ℂ) ≃ₗ[ℂ] (∀ b : β, Fin (r b) → Fin (s b) → ℂ))), (∀ v z, ∑ b, ∑ p, ∑ q, ‖Φ v z b p q‖ ^ 2 = ∑ i, ‖z i‖ ^ 2) → ∀ (M : ∀ b : β, Submodule ℤ (ι → Fin (r b) → Fin (s b) → ℂ)), (∀ b, ∃ _ : DiscreteTopology (M b), IsZLattice ℝ (M b)) → ∀ L : Submodule ℤ (ι → κ → ℂ), (∀ z, z ∈ L ↔ ∀ b, (fun v => Φ v (z v) b) ∈ M b) → ∃ _ : DiscreteTopology L, IsZLattice ℝ L ∧ ZLattice.covolume L volume = ∏ b, ZLattice.covolume (M b) volume := by
  first | exact @GlobalTheory.CovPi.covolume_pi_unitary | exact GlobalTheory.CovPi.covolume_pi_unitary | (intros; apply GlobalTheory.CovPi.covolume_pi_unitary <;> assumption)
end _root_.GlobalTheory.T

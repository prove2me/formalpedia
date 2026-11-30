-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.theta_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:46:07.42505+00:00
-- url     : https://prove2.me/submissions/4b481720-214e-45fd-8c5c-d342b5a7217a

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_0b.hex_52.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_val
import Theorems.hex_0a.hex_bd.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_lowSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution (σ : L →+* L) {g : GL (Fin n) L} (hg : g ∈ (lowSub : Subgroup (GL (Fin n) L))) :
    theta σ g ∈ (lowSub : Subgroup (GL (Fin n) L)) := by
  have h := mem_lowSub.1 (lowSub.inv_mem hg)
  refine mem_lowSub.2 ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [theta_val]
    show σ _ = 0
    rw [h.1 _ _ (Fin.rev_lt_rev.2 hij), map_zero]
  · rw [theta_val]
    show σ _ = 1
    rw [h.2, map_one]
end GlobalTheory.CompanionTheory.IwUnit

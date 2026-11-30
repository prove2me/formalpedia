-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_CycleCount__eig_in_1e3950a4dedb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:51:12.761241+00:00
-- url     : https://prove2.me/submissions/07aec035-477a-4efa-bf99-30de05cbff9e

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycleCount₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
namespace LateralTheory.DivDb.CycleCount₂
theorem _root_.solution [IsAlgClosed C] (W : Submodule C (Fin N → C)) (M : Mat C N)
    (hW : ∀ u ∈ W, M *ᵥ u ∈ W) (hne : ∃ u ∈ W, u ≠ 0) :
    ∃ u ∈ W, u ≠ 0 ∧ ∃ c : C, M *ᵥ u = c • u := by
  obtain ⟨u0, hu0, hu0'⟩ := hne
  have hW' : ∀ u ∈ W, Matrix.toLin' M u ∈ W := fun u hu => by
    rw [Matrix.toLin'_apply]; exact hW u hu
  let f : Module.End C W := (Matrix.toLin' M).restrict hW'
  have : Nontrivial W := ⟨⟨⟨u0, hu0⟩, 0, fun h => hu0' (by simpa using congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  refine ⟨x, x.2, fun h => hx.2 (Subtype.ext h), c, ?_⟩
  have := congrArg Subtype.val hx.apply_eq_smul
  simpa [f, LinearMap.restrict_apply, Matrix.toLin'_apply] using this
end LateralTheory.DivDb.CycleCount₂

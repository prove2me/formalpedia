-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichIso.tildeMap_tildeFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:40:57.244167+00:00
-- url     : https://prove2.me/submissions/cbdb7ba5-69b0-4474-9c69-bcdfb6db4be1

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Theorems.hex_cf.hex_b2.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_extMap_extFrob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T}
variable (G : T.TeichIso)
variable (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichIso
theorem _root_.solution (h : ∀ x, G.ψ (F.φ x) = F.φ (G.ψ x)) (x : T.RobbaTilde) :
    G.tildeMap (F.tildeFrob x) = F.tildeFrob (G.tildeMap x) := by
  obtain ⟨σ, y, rfl⟩ := T.exists_ofRad x
  rw [F.tildeFrob_ofRad, tildeMap_ofRad, tildeMap_ofRad, F.tildeFrob_ofRad, G.extMap_extFrob F h]
end GroundTheory.PAdicHodge.TeichLift.TeichIso

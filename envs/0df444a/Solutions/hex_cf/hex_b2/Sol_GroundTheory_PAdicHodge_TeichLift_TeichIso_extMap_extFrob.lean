-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichIso.extMap_extFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:29:21.412175+00:00
-- url     : https://prove2.me/submissions/a399bfa9-3474-41a2-b83d-6eacf5adf495

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Theorems.hex_48.hex_e8.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_toB_frob_comm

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
theorem _root_.solution (h : ∀ x, G.ψ (F.φ x) = F.φ (G.ψ x)) (σ : Set.Ioo (0 : ℝ) 1)
    (x : T.RobbaExt σ) :
    G.extMap (F.powRadius σ) (F.extFrob σ x) = F.extFrob σ (G.extMap σ x) :=
  Completion.induction_on x
    (isClosed_eq (Completion.continuous_map.comp Completion.continuous_map)
      (Completion.continuous_map.comp Completion.continuous_map))
    fun b => by
      rw [TeichFrob.extFrob_coe, extMap_coe, extMap_coe, TeichFrob.extFrob_coe]
      congr 1
      exact Subtype.ext (G.toB_frob_comm F h (b : T.B))
end GroundTheory.PAdicHodge.TeichLift.TeichIso

-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.tildeFrob_sub_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:34:48.917156+00:00
-- url     : https://prove2.me/submissions/cc11d0dd-2f6c-433a-bbf7-8024152231d6

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_19.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_extFrob_sub_eq
import Theorems.hex_d3.hex_03.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__Ext_fbe22717fa4b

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) (c : ℕ) (y : T.RobbaTilde) :
    ∃ x : T.RobbaTilde, F.tildeFrob x - T.πTilde ^ c * x = y := by
  obtain ⟨σ, y0, rfl⟩ := T.exists_ofRad y
  have h : ((F.powRadius (F.rootRadius σ) : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ σ := by
    rw [F.powRadius_rootRadius]
  obtain ⟨x0, hx0⟩ := F.exists_extFrob_sub_eq ha c (F.rootRadius σ) (T.res h y0)
  refine ⟨T.ofRad (F.rootRadius σ) x0, ?_⟩
  rw [F.tildeFrob_ofRad, ← T.ofRad_res (F.powRadius_le_self (F.rootRadius σ)) x0,
    ← ofRad_πExt (F.powRadius (F.rootRadius σ)), ← map_pow, ← map_mul, ← map_sub, hx0,
    T.ofRad_res]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob

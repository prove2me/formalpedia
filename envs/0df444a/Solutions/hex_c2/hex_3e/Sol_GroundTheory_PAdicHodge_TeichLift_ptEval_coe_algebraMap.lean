-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ptEval_coe_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:37.160698+00:00
-- url     : https://prove2.me/submissions/d0836ab4-a270-472e-91b2-16d6c865326f

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe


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
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {η : T.int} (hη : T.IsPrimOne η) {ρ0 : Set.Ioo (0 : ℝ) 1}
    (hr : T.ptRad η ≤ ρ0) {X : Γ} (hX : algebraMap Γ T.B X ∈ T.Econ ρ0) :
    T.ptEval hη hr ((⟨algebraMap Γ T.B X, hX⟩ : T.Econ ρ0) : T.RobbaExt ρ0) = T.ptE hη X := by
  rw [ptEval_coe]
  exact T.ptEvalB_algebraMap hη X
end GroundTheory.PAdicHodge.TeichLift

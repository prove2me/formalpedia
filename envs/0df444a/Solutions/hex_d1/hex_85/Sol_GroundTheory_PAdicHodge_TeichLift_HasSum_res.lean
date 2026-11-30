-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.HasSum.res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:00:46.903954+00:00
-- url     : https://prove2.me/submissions/05092598-be55-46d6-ab52-d3b32ab8400d

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Theorems.hex_41.hex_e7.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_res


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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ0 : Set.Ioo (0 : ℝ) 1}
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
namespace HasSum
theorem _root_.solution {ι : Type*} {f : ι → T.RobbaExt ρ0} {s : T.RobbaExt ρ0} (hs : HasSum f s)
    {ρ1 : Set.Ioo (0 : ℝ) 1} (h : (ρ1 : ℝ) ≤ ρ0) :
    HasSum (fun i => T.res h (f i)) (T.res h s) :=
  hs.map (T.res h) (T.continuous_res h)
end HasSum
end GroundTheory.PAdicHodge.TeichLift

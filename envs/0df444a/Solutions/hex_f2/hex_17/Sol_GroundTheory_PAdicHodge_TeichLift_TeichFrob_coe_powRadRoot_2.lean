-- Prove2me | solution 2 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:02:52.510656+00:00
-- url     : https://prove2.me/submissions/e269f8e6-fd3a-4148-bf41-ef1b9aeb3a29

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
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
theorem solution {τ : Set.Ioo (0 : ℝ) 1} (r : Set.Ioc (0 : ℝ) (F.rootRadius τ)) :
    ((F.powRadRoot r : Set.Ioc (0 : ℝ) τ) : ℝ) = (r : ℝ) ^ p ^ F.a := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold F.a; first | rfl | simp_all | ring | omega | grind | aesop)

-- Prove2me | Theorems.hex_10.hex_c3.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_toB_symm_apply
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichIso.toB_symm_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:18:26.067162+00:00
-- url     : https://prove2.me/theorems/10c36ffa-7e50-58c1-a120-08d1f8b3d7a6
-- title:
--   Teich Iso: to B symm apply
-- statement:
--   The Teich Iso construction uses the to B symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L135-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L135-L135

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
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

theorem GroundTheory.PAdicHodge.TeichLift.TeichIso.toB_symm_apply (b : T.B) : G.toB.symm b = G.symm.toB b := by sorry

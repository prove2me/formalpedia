-- Prove2me | Theorems.hex_40.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_edagEquiv_apply
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichIso.edagEquiv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:18:19.558562+00:00
-- url     : https://prove2.me/theorems/40b503a0-bbc9-5011-9c37-ad8725d9c7ae
-- title:
--   Teich Iso: edag Equiv apply
-- statement:
--   The Teich Iso construction uses the edag Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L175-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L175-L175

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Theorems.hex_87.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagEquiv_apply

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichIso.edagEquiv_apply (b : T.Edag) : (G.edagEquiv b : T.B) = G.toB (b : T.B) := by sorry

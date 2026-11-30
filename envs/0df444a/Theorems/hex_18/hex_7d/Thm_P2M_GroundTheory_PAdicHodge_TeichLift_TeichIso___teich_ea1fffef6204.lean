-- Prove2me | Theorems.hex_18.hex_7d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichIso___teich_ea1fffef6204
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichIso___teich_ea1fffef6204
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:18:27.603149+00:00
-- url     : https://prove2.me/theorems/187d1954-3a21-52b6-8cb6-8009d9977dfb
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Iso   teich ea1fffef6204: P2 M Ground Theory PAdic Hodge Teich Lift Teich Iso   teich ea1fffef6204
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Iso   teich ea1fffef6204 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Iso   teich ea1fffef6204 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L68-L69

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichIso___teich_ea1fffef6204 (c : L) : G.ψ (T.teich c) = T.teich (G.g c) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichIso».«ψ_teich» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichIso___teich_ea1fffef6204

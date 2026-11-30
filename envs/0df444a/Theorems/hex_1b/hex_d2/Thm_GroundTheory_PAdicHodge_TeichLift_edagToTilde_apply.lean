-- Prove2me | Theorems.hex_1b.hex_d2.Thm_GroundTheory_PAdicHodge_TeichLift_edagToTilde_apply
-- name    : GroundTheory.PAdicHodge.TeichLift.edagToTilde_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:53:46.449561+00:00
-- url     : https://prove2.me/theorems/1bd22564-5982-54bb-ad3a-6033f4414b82
-- title:
--   Teich Lift: edag To Tilde apply
-- statement:
--   The Teich Lift construction uses the edag To Tilde apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnion.lean#L132-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnion.lean#L132-L134

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Theorems.hex_41.hex_52.Thm_GroundTheory_PAdicHodge_TeichLift_Econ_le_Edag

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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.edagToTilde_apply {ρ0 : Set.Ioo (0 : ℝ) 1} {b : T.B} (hb : b ∈ T.Econ ρ0) :
    T.edagToTilde ⟨b, T.Econ_le_Edag ρ0 hb⟩ = T.econToTilde ρ0 ⟨b, hb⟩ := by sorry

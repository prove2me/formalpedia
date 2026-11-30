-- Prove2me | Theorems.hex_15.hex_96.Thm_GroundTheory_PAdicHodge_TeichLift_exists_mem_annulus
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_mem_annulus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:48:24.57168+00:00
-- url     : https://prove2.me/theorems/159603fa-d9e7-5043-ad33-dbf7aa9b3343
-- title:
--   Teich Lift: exists mem annulus
-- statement:
--   The Teich Lift construction uses the exists mem annulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L115-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L115-L125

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

theorem GroundTheory.PAdicHodge.TeichLift.exists_mem_annulus (r : ℕ → Set.Ioo (0 : ℝ) 1) (hr0 : Tendsto (fun t => (r t : ℝ)) atTop (𝓝 0))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ r 0) : ∃ s, (r (s + 1) : ℝ) ≤ ρ ∧ ρ ≤ r s := by sorry

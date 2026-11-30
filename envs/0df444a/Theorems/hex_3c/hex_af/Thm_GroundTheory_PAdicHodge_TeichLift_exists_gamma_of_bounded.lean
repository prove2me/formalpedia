-- Prove2me | Theorems.hex_3c.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_exists_gamma_of_bounded
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_gamma_of_bounded
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:35:05.763239+00:00
-- url     : https://prove2.me/theorems/3caf8d00-1fa6-5fe0-90cd-0cd638f889c7
-- title:
--   Teich Lift: exists gamma of bounded
-- statement:
--   The Teich Lift construction uses the exists gamma of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L227-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L227-L433

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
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
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]

theorem GroundTheory.PAdicHodge.TeichLift.exists_gamma_of_bounded {z : T.RobbaExt ρ1} {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ ρ, T.extNorm ρ1 ρ z ≤ C) :
    ∃ (X : Γ) (hX : algebraMap Γ T.B X ∈ T.Econ (halfRad ρ1)),
      T.res (halfRad_le ρ1) z = ((⟨_, hX⟩ : T.Econ (halfRad ρ1)) : T.RobbaExt _) := by sorry

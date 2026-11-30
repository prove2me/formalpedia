-- Prove2me | Theorems.hex_0d.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_exists_gamma_approx
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_gamma_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:17.573287+00:00
-- url     : https://prove2.me/theorems/0d9910e0-db8f-5437-a0de-58f34b8950f7
-- title:
--   Teich Lift: exists gamma approx
-- statement:
--   The Teich Lift construction uses the exists gamma approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L127-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L127-L175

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

theorem GroundTheory.PAdicHodge.TeichLift.exists_gamma_approx {z : T.RobbaExt ρ1} {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ ρ, T.extNorm ρ1 ρ z ≤ C) (σ : Set.Ioc (0 : ℝ) ρ1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ (X : Γ) (hX : algebraMap Γ T.B X ∈ T.Econ ρ1),
      (∀ m : ℕ, ‖T.coeff X m‖ * (ρ1 : ℝ) ^ (m : ℤ) ≤ C + 1) ∧
      ∀ ρ : Set.Ioc (0 : ℝ) ρ1, (σ : ℝ) ≤ ρ →
        T.extNorm ρ1 ρ (z - ((⟨_, hX⟩ : T.Econ ρ1) : T.RobbaExt ρ1)) ≤
          max ε ((C + 1) * (σ / ρ)) := by sorry

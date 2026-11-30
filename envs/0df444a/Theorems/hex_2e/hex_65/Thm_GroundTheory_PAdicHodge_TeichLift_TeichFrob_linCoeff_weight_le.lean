-- Prove2me | Theorems.hex_2e.hex_65.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_linCoeff_weight_le
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.linCoeff_weight_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:28:00.145996+00:00
-- url     : https://prove2.me/theorems/2e652849-8923-438a-96d3-227b4fd1c876
-- title:
--   Teich Frob: lin Coeff weight le
-- statement:
--   The Teich Frob construction uses the lin Coeff weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMLinear.lean#L75-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMLinear.lean#L75-L149

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob}

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.linCoeff_weight_le (ha : 0 < F.a) {α γ y : Γ} (hα : α ∈ T.int) {r : ℕ → L → L}
    (hr : ∀ n e, T.red α * T.red F.u ^ n * r n e ^ p ^ F.a - T.red γ * r n e + e = 0)
    (hα1 : ‖T.red α‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : ConvergesAt (T.zcoeff γ) ρ) (hy : ConvergesAt (T.zcoeff y) ρ) {Y : ℝ} (hY : 0 ≤ Y)
    (hγY : gaussNorm (T.zcoeff γ) ρ ≤ Y ^ (p ^ F.a - 1))
    (hyY : gaussNorm (T.zcoeff y) ρ ≤ Y ^ p ^ F.a) (n : ℕ) :
    ‖F.linCoeff α γ y r n‖ * ρ ^ n ≤ Y := by sorry

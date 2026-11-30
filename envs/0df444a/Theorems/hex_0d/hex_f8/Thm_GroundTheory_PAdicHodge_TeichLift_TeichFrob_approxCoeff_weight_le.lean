-- Prove2me | Theorems.hex_0d.hex_f8.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_approxCoeff_weight_le
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.approxCoeff_weight_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:13.62721+00:00
-- url     : https://prove2.me/theorems/0df89308-11d2-5192-9024-f441830e6f94
-- title:
--   Teich Frob: approx Coeff weight le
-- statement:
--   The Teich Frob construction uses the approx Coeff weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L168-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L168-L223

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
variable {F}

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.approxCoeff_weight_le (ha : 0 < F.a) {w : Γ} {r : ℕ → L → L}
    (hr : ∀ n e, T.red F.u ^ n * r n e ^ p ^ F.a - T.red w * r n e + e = 0)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hw : ConvergesAt (T.zcoeff w) ρ) {Y : ℝ} (hY : 0 ≤ Y)
    (hW : gaussNorm (T.zcoeff w) ρ ≤ Y ^ (p ^ F.a - 1)) (n : ℕ) :
    ‖F.approxCoeff w r n‖ * ρ ^ n ≤ Y := by sorry

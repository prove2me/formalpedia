-- Prove2me | Theorems.hex_37.hex_07.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_zcoeff_mono
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_zcoeff_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:20.415051+00:00
-- url     : https://prove2.me/theorems/370759d2-325a-420c-ac9a-f561539f4e96
-- title:
--   Teich Lift: gauss Norm zcoeff mono
-- statement:
--   The Teich Lift construction uses the gauss Norm zcoeff mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L76-L84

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

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_zcoeff_mono {x : Γ} {σ ρ : ℝ} (hσ0 : 0 < σ) (hσρ : σ ≤ ρ)
    (hx : ConvergesAt (T.zcoeff x) ρ) : gaussNorm (T.zcoeff x) σ ≤ gaussNorm (T.zcoeff x) ρ := by sorry

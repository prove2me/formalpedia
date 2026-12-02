-- Prove2me | Theorems.hex_33.hex_d9.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_fwdSum_sub_le
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_fwdSum_sub_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:22:55.55089+00:00
-- url     : https://prove2.me/theorems/33d9e9b6-3e08-5649-a55b-469381814635
-- title:
--   Teich Frob: gauss Norm fwd Sum sub le
-- statement:
--   The Teich Frob construction uses the gauss Norm fwd Sum sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L256-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L256-L271

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_fwdSum_sub_le (c : ℕ) {w : T.B} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hw : ∀ n, ‖T.coeffB w n‖ ≤ θ) {K K' : ℕ} (hKK' : K ≤ K') {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k, K ≤ k → ρ ^ (-((c * k : ℕ) : ℤ)) * θ ^ ((p ^ F.a) ^ k - 1) *
      gaussNorm (T.coeffB w) ρ ≤ M) :
    ConvergesAt (T.coeffB (F.fwdSum c w K' - F.fwdSum c w K)) ρ ∧
      gaussNorm (T.coeffB (F.fwdSum c w K' - F.fwdSum c w K)) ρ ≤ M := by sorry

-- Prove2me | Theorems.hex_25.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_bound_of_eventually_antitone
-- name    : GroundTheory.PAdicHodge.TeichLift.bound_of_eventually_antitone
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:49:22.89396+00:00
-- url     : https://prove2.me/theorems/2532dde8-ec30-59eb-8010-b9bf531b5579
-- title:
--   Teich Lift: bound of eventually antitone
-- statement:
--   The Teich Lift construction uses the bound of eventually antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L159-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L159-L169

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
omit hRE

theorem GroundTheory.PAdicHodge.TeichLift.bound_of_eventually_antitone {c : ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k) {k1 : ℕ}
    (h : ∀ k ≥ k1, c (k + 1) ≤ c k) : ∃ M, ∀ k, c k ≤ M := by sorry

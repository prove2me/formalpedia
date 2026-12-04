-- Prove2me | Theorems.hex_07.hex_e1.Thm_GroundTheory_PAdicHodge_TeichLift_exists_adjusted
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_adjusted
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:49:24.678156+00:00
-- url     : https://prove2.me/theorems/07e1d3de-c279-5fd7-90e6-e82bb49c9831
-- title:
--   Teich Lift: exists adjusted
-- statement:
--   The Teich Lift construction uses the exists adjusted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L17-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L17-L84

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

theorem GroundTheory.PAdicHodge.TeichLift.exists_adjusted {g y a b : T.RobbaExt ρ0} (hab : a * g + b * y = 1) {s : ℝ} (hs : 0 ≤ s)
    (hg1 : ∀ ρ : Set.Ioc (0 : ℝ) ρ0, s ≤ ρ → T.extNorm ρ0 ρ g = 1)
    (hgW : ∀ ρ : Set.Ioc (0 : ℝ) ρ0, s ≤ ρ → T.extNorm ρ0 ρ (g - 1) ≤ s / ρ)
    (σ : Set.Ioc (0 : ℝ) ρ0) (hσ : 2 * s ≤ σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a' b' : T.RobbaExt ρ0, a' * g + b' * y = 1 ∧ ∀ ρ : Set.Ioc (0 : ℝ) ρ0, (σ : ℝ) ≤ ρ →
      T.extNorm ρ0 ρ b' ≤ ε ∧ T.extNorm ρ0 ρ (b' * y) ≤ ε ∧
        T.extNorm ρ0 ρ (a' - 1) ≤ max ε (s / ρ) := by sorry

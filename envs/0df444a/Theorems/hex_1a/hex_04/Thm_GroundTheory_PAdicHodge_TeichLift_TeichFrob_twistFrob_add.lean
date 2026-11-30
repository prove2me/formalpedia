-- Prove2me | Theorems.hex_1a.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_add
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistFrob_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:35:40.7801+00:00
-- url     : https://prove2.me/theorems/1a042b04-57aa-459f-8b16-a1507610cef7
-- title:
--   Teich Frob: twist Frob add
-- statement:
--   The Teich Frob construction uses the twist Frob add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L81-L85

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistFrob_add {τ : Set.Ioo (0 : ℝ) 1} (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ)
    (w w' : Fin n → T.RobbaExt τ) :
    F.twistFrob A N τ hτ (w + w') = F.twistFrob A N τ hτ w + F.twistFrob A N τ hτ w' := by sorry

-- Prove2me | Theorems.hex_3d.hex_6b.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_sub
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistFrob_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:33:44.618007+00:00
-- url     : https://prove2.me/theorems/3d6b79bd-3c02-5cc1-9ca5-24763dbe9e02
-- title:
--   Teich Frob: twist Frob sub
-- statement:
--   The Teich Frob construction uses the twist Frob sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L92-L95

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistFrob_sub {τ : Set.Ioo (0 : ℝ) 1} (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ)
    (w w' : Fin n → T.RobbaExt τ) :
    F.twistFrob A N τ hτ (w - w') = F.twistFrob A N τ hτ w - F.twistFrob A N τ hτ w' := by sorry

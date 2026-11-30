-- Prove2me | Theorems.hex_13.hex_a2.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_fixed_of_approx
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_fixed_of_approx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:50:47.994132+00:00
-- url     : https://prove2.me/theorems/13a26d5a-b776-5003-ac94-3afd3c71f196
-- title:
--   Teich Frob: exists fixed of approx
-- statement:
--   The Teich Frob construction uses the exists fixed of approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGlue.lean#L20-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGlue.lean#L20-L124

import Mathlib
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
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
variable {F : T.TeichFrob} {n : ℕ}

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_fixed_of_approx (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ) (U : ℕ → Fin n → T.RobbaExt ρ)
    (hU1 : SeqCauchy U (topRad ρ)) (hU2 : SeqCauchy U (F.radPow ρ))
    (hsmall : SeqSmall (fun J => twistDiff (F := F) A N (U J)) (topRad (F.powRadius ρ))) :
    ∃ g : Fin n → T.RobbaExt ρ, (∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ i,
        T.extNorm ρ (topRad ρ) (g i - U J i) ≤ ε ∧ T.extNorm ρ (F.radPow ρ) (g i - U J i) ≤ ε) ∧
      twistDiff (F := F) A N g = 0 := by sorry

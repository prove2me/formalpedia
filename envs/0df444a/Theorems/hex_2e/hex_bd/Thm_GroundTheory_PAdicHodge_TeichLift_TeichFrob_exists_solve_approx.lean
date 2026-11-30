-- Prove2me | Theorems.hex_2e.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_solve_approx
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_solve_approx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:50:28.996814+00:00
-- url     : https://prove2.me/theorems/2ebd6bd1-c98d-56b9-8b42-a15c06b3b06e
-- title:
--   Teich Frob: exists solve approx
-- statement:
--   The Teich Frob construction uses the exists solve approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L197-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L197-L341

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_solve_approx (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (N : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hAσ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A i j) ≤ C)
    (hA'σ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A' i j) ≤ C)
    (hA'σ2 : ∀ i j, T.extNorm ρ (F.radPow2 ρ) (A' i j) ≤ C)
    (hN : 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1)
    (y : Fin n → T.B) (hy : ∀ i, T.ConvAll (y i)) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ i, gaussNorm (T.coeffB (y i)) (F.powRadius ρ) ≤ Y) :
    ∃ z : Fin n → T.RobbaExt ρ,
      (∀ i, T.extNorm (F.powRadius ρ) (topRad _) (F.twistFrob A N ρ (F.powRadius_le_self ρ) z i -
        T.res (F.powRadius_le_self ρ) (z i) - T.ofAll (y i) (hy i) (F.powRadius ρ)) ≤ Y / 2) ∧
      (∀ i, T.extNorm ρ (F.radPow ρ) (z i) ≤ Y) ∧
      (∀ i, T.extNorm ρ (topRad ρ) (z i) ^ p ^ F.a ≤ C * Y) := by sorry

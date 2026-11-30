-- Prove2me | Theorems.hex_0d.hex_f6.Thm_GlobalTheory_MirAvg_zOf_mul_mirEl_eq_zero
-- name    : GlobalTheory.MirAvg.zOf_mul_mirEl_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:55:40.56058+00:00
-- url     : https://prove2.me/theorems/0df6b800-1e56-55d7-a346-5fe1a823ff83
-- title:
--   Mir Avg: z Of mul mir El eq zero
-- statement:
--   The Mir Avg construction uses the z Of mul mir El eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L145-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L145-L152

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_e6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentral
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentMulMirabolicDetAverageEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.MirAvg
open Classical

theorem GlobalTheory.MirAvg.zOf_mul_mirEl_eq_zero : ∀ (g : ℕ) [Fact g.Prime] (r : ℕ) (ψ : Gn g r → ℂ), IsIrr ψ →
    ∀ (θ : (ZMod g)ˣ →* ℂˣ) (a : Fin r → ZMod g)
    (b : Bool), tr (mirEl θ a b) ψ = 0 → zOf ψ * mirEl θ a b = 0 := by sorry

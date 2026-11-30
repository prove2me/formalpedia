-- Prove2me | Theorems.hex_00.hex_7a.Thm_GlobalTheory_MirAvg_Kill_coeff_sum_single
-- name    : GlobalTheory.MirAvg.Kill.coeff_sum_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:58:53.917198+00:00
-- url     : https://prove2.me/theorems/007a0a02-8a88-5cd5-aa07-2d47a399058b
-- title:
--   Kill: coeff sum single
-- statement:
--   The Kill construction uses the coeff sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L32-L35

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
open GlobalTheory GlobalTheory.MirAvg GlobalTheory.MirAvg.Kill
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.MirAvg.Kill.coeff_sum_single (F : G → ℂ) (x : G) :
    (∑ h : G, MonoidAlgebra.single h (F h)).coeff x = F x := by sorry

-- Prove2me | Theorems.hex_07.hex_d7.Thm_GlobalTheory_BK_EIn_pow_eq_factorial_mul_Ediv
-- name    : GlobalTheory.BK.EIn_pow_eq_factorial_mul_Ediv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:00:00.051941+00:00
-- url     : https://prove2.me/theorems/07d7e4df-3834-5e72-b1b5-48b435ac7b7d
-- title:
--   BK: EIn pow eq factorial mul Ediv
-- statement:
--   The BK construction uses the EIn pow eq factorial mul Ediv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XPowSmulMemPrimePowAddFiltrationPhiModule.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XPowSmulMemPrimePowAddFiltrationPhiModule.lean#L13-L20

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_24.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XPowSmulMemPrimePowAddFiltrationPhiModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e]

theorem GlobalTheory.BK.EIn_pow_eq_factorial_mul_Ediv (i : ℕ) :
    EIn l e (S O K e) ^ i = (i.factorial : S O K e) * ⟨Ediv K l e i, Ediv_mem_S l e i⟩ := by sorry

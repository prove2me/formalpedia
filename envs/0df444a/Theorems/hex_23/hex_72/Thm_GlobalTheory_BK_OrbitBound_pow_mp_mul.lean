-- Prove2me | Theorems.hex_23.hex_72.Thm_GlobalTheory_BK_OrbitBound_pow_mp_mul
-- name    : GlobalTheory.BK.OrbitBound.pow_mp_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:58:45.593451+00:00
-- url     : https://prove2.me/theorems/23722866-196c-4e61-8ed8-a7b8ec69d90a
-- title:
--   Orbit Bound: pow mp mul
-- statement:
--   The Orbit Bound construction uses the pow mp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxFrobeniusOrbitLengthDiffBoundsZmod.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxFrobeniusOrbitLengthDiffBoundsZmod.lean#L26-L27

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Function Finset
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.OrbitBound
variable {e : ℕ} (u : ZMod e)
variable {a : ℕ} (ha : 0 < a) (hu : u ^ a = 1)
include ha hu

theorem GlobalTheory.BK.OrbitBound.pow_mp_mul (x : ZMod e) : u ^ minimalPeriod (fun y => u * y) x * x = x := by sorry

-- Prove2me | Theorems.hex_05.hex_0e.Thm_GlobalTheory_LcImage_exists_mul_intCast_eq
-- name    : GlobalTheory.LcImage.exists_mul_intCast_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:50:04.212352+00:00
-- url     : https://prove2.me/theorems/050e4aa7-abdf-54d8-9853-9a1a80d23a5b
-- title:
--   Lc Image: exists mul int Cast eq
-- statement:
--   The Lc Image construction uses the exists mul int Cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemTameDescentClassEqOfPowMem.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemTameDescentClassEqOfPowMem.lean#L17-L44

import Mathlib
import Definitions.hex_69.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuationStatement
import Definitions.hex_99.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatumStatement
import Definitions.hex_9f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemTameDescentClassEqOfPowMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LcImage
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction

theorem GlobalTheory.LcImage.exists_mul_intCast_eq {O K : Type} [CommRing O] [NormedField K] [Algebra O K]
    [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] {r : ℤ} (hr : r ≠ 0)
    {m : ℕ} (hm : padicValInt l r ≤ m) : ∃ t : O, algebraMap O K t * (r : K) = (l : K) ^ m := by sorry

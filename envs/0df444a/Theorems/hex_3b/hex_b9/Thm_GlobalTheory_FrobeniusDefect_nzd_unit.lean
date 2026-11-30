-- Prove2me | Theorems.hex_3b.hex_b9.Thm_GlobalTheory_FrobeniusDefect_nzd_unit
-- name    : GlobalTheory.FrobeniusDefect.nzd_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:17.46424+00:00
-- url     : https://prove2.me/theorems/3bb91597-f11c-51f5-8bbf-ff980ea94273
-- title:
--   Frobenius Defect: nzd unit
-- statement:
--   The Frobenius Defect construction uses the nzd unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L18-L20

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusDefect
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.FrobeniusDefect.nzd_unit {a : R} (ha : ∀ x : R, a * x = 0 → x = 0) (v : Rˣ) :
    ∀ x : R, (a * v) * x = 0 → x = 0 := by sorry

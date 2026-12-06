-- Prove2me | Theorems.hex_17.hex_f8.Thm_PositivityTheory_LocInh_fund_cancel
-- name    : PositivityTheory.LocInh.fund_cancel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:19.521558+00:00
-- url     : https://prove2.me/theorems/17f81f36-b52e-5813-a852-b28b66633aa7
-- title:
--   Loc Inh: fund cancel
-- statement:
--   The Loc Inh construction uses the fund cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L43-L53

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem PositivityTheory.LocInh.fund_cancel {A C R Q : Type} [CommRing A] [CommRing C] [CommRing R] [IsDomain R] [Field Q]
    {k : A →+* C} {i : A →+* R} {I : C →+* R} (hI : ∀ x, I (k x) = i x) {r : Q →+* C}
    {s : Q →+* R} (hr : ∀ q, I (r q) = s q) {p m n : ℕ} (hp : (p : Q) ≠ 0) {t y : A}
    (ht : i t ≠ 0) {z : R} (h : i y = i (p : A) ^ m * i t ^ n * z) {q : Q}
    (hq : k y = r q * k t ^ n) : z = s (q / (p : Q) ^ m) := by sorry

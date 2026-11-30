-- Prove2me | Theorems.hex_1e.hex_76.Thm_GlobalTheory_LocFieldOfDVR_exists_pow_lt_of_lt_one
-- name    : GlobalTheory.LocFieldOfDVR.exists_pow_lt_of_lt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:32:19.239356+00:00
-- url     : https://prove2.me/theorems/1e76adfe-b7e7-5e0b-bfc2-817cd296be2f
-- title:
--   Loc Field Of DVR: exists pow lt of lt one
-- statement:
--   The Loc Field Of DVR construction uses the exists pow lt of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsNonarchimedeanLocalField.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsNonarchimedeanLocalField.lean#L13-L25

import Mathlib
import Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IndefiniteRowSideFullHecke.FrameCoefficientData GlobalTheory.NonGenericCompare
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LocFieldOfDVR
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped WithZero

theorem GlobalTheory.LocFieldOfDVR.exists_pow_lt_of_lt_one (a c : ℤᵐ⁰) (ha : a ≠ 0) (ha1 : a < 1) (hc : c ≠ 0) :
    ∃ n : ℕ, a ^ n < c := by sorry

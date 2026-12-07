-- Prove2me | Theorems.hex_38.hex_b7.Thm_GlobalTheory_FrobeniusPower_finite_Fq
-- name    : GlobalTheory.FrobeniusPower.finite_Fq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:13.282951+00:00
-- url     : https://prove2.me/theorems/38b75943-d66e-55ed-8834-b8415dc29dc3
-- title:
--   Frobenius Power: finite Fq
-- statement:
--   The Frobenius Power construction uses the finite Fq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomEqPowFrob.lean#L26-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomEqPowFrob.lean#L26-L41

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_4e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomEqPowFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobeniusPower
open Polynomial

theorem GlobalTheory.FrobeniusPower.finite_Fq (l : ℕ) [hl : Fact (Nat.Prime l)] (a : ℕ) [NeZero a] : Finite (GlobalTheory.BKReal.Fq l a) := by sorry

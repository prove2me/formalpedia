-- Prove2me | Theorems.hex_2e.hex_7a.Thm_P2M_GlobalTheory_GalStep__A_ev_eis_eq_b7cf2de22d04
-- name    : P2M_GlobalTheory_GalStep__A_ev_eis_eq_b7cf2de22d04
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:39.091054+00:00
-- url     : https://prove2.me/theorems/2e7a1da7-8a04-53f7-81bf-81dbcecfc1d5
-- title:
--   P2 M Global Theory Gal Step  A ev eis eq b7cf2de22d04: P2 M Global Theory Gal Step  A ev eis eq b7cf2de22d04
-- statement:
--   The P2 M Global Theory Gal Step  A ev eis eq b7cf2de22d04 construction uses the P2 M Global Theory Gal Step  A ev eis eq b7cf2de22d04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisEisensteinEvalEqMulUnitCoeffDeRhamPlus.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisEisensteinEvalEqMulUnitCoeffDeRhamPlus.lean#L20-L37

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEisensteinEvalEqMulUnitCoeffDeRhamPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GalStep
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_GalStep__A_ev_eis_eq_b7cf2de22d04 {e : ℕ} [NeZero e] (ϖ : PiSys l e) (g : GQ l) :
    ∃ u : Ainf l, IsUnit u ∧ Per.σA g (ϖ.ev 1 (eis l 1 e)) = ϖ.ev 1 (eis l 1 e) * u := by sorry

alias «GlobalTheory».«GalStep».«σA_ev_eis_eq» := P2M_GlobalTheory_GalStep__A_ev_eis_eq_b7cf2de22d04

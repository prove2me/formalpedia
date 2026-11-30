-- Prove2me | Theorems.hex_2d.hex_f5.Thm_GlobalTheory_PhiGam_SenShift_mem_iSup_comap_pow
-- name    : GlobalTheory.PhiGam.SenShift.mem_iSup_comap_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:47.255249+00:00
-- url     : https://prove2.me/theorems/2df52673-47f4-578d-87fa-7ddee8914d5e
-- title:
--   Sen Shift: mem i Sup comap pow
-- statement:
--   The Sen Shift construction uses the mem i Sup comap pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenMultiplicityShiftLatticeVariablePow.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenMultiplicityShiftLatticeVariablePow.lean#L10-L18

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityShiftLatticeVariablePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.SenShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.PhiGam.SenShift.mem_iSup_comap_pow {k U : Type} [Field k] [AddCommGroup U] [Module k U] (S : Module.End k U)
    (Q : Submodule k U) (hQ : ∀ p ∈ Q, S p ∈ Q) (u : U) :
    u ∈ (⨆ m : ℕ, Q.comap (S ^ m)) ↔ ∃ m : ℕ, (S ^ m) u ∈ Q := by sorry

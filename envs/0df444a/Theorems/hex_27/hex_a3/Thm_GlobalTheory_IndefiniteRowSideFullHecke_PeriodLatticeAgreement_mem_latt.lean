-- Prove2me | Theorems.hex_27.hex_a3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLatticeAgreement_mem_latt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.mem_latt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:06:59.181394+00:00
-- url     : https://prove2.me/theorems/27a380bd-3309-4162-9f12-741ceaf6e921
-- title:
--   Period Lattice Agreement: mem latt
-- statement:
--   The Period Lattice Agreement construction uses the mem latt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodLatticeAgreement.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodLatticeAgreement.lean#L50-L50

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
open Formalism.MainNotions.TaylorLogMetric
open scoped UpperHalfPlane

theorem GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.mem_latt {ω₁ τ w : ℂ} : w ∈ latt ω₁ τ ↔ ∃ m n : ℤ, w = ω₁ * ((m : ℂ) + (n : ℂ) * τ) := by sorry

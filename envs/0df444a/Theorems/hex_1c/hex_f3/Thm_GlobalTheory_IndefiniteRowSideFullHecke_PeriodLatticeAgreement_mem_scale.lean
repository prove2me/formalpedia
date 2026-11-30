-- Prove2me | Theorems.hex_1c.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLatticeAgreement_mem_scale
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.mem_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:06:23.22612+00:00
-- url     : https://prove2.me/theorems/1cf35fb0-8e44-568f-8d2a-00dd37eb7067
-- title:
--   Period Lattice Agreement: mem scale
-- statement:
--   The Period Lattice Agreement construction uses the mem scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodLatticeAgreement.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodLatticeAgreement.lean#L52-L53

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.mem_scale {c w : ℂ} {Λ : AddSubgroup ℂ} : w ∈ scale c Λ ↔ ∃ v ∈ Λ, c * v = w := by sorry

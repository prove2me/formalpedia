-- Prove2me | Theorems.hex_19.hex_64.Thm_GlobalTheory_Cyc_map_mem_clAlg
-- name    : GlobalTheory.Cyc.map_mem_clAlg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:08:16.429643+00:00
-- url     : https://prove2.me/theorems/1964a18e-d462-5595-bc2c-cbc017043f1d
-- title:
--   Cyc: map mem cl Alg
-- statement:
--   The Cyc construction uses the map mem cl Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L299-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L299-L305

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}

theorem GlobalTheory.Cyc.map_mem_clAlg {S S' : Subalgebra ℤ_[l] (WCb l)} (σ : WCb l →+* WCb l)
    (h : ∀ x ∈ S, σ x ∈ clAlg S') {x : WCb l} (hx : x ∈ clAlg S) : σ x ∈ clAlg S' := by sorry
